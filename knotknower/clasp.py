"""Search for failing sums of two two-bridge knots, starting from the knot after the first change.

    python -m knotknower.clasp --fixed 7 --partner 41 --seconds 4 --workers 4
    python -m knotknower.clasp --small 6 16 --seconds 3
    python -m knotknower.clasp --knot 9_13 --crossings 11 13 --seconds 4
    python -m knotknower.clasp --arms-of 9_13 5_1 --cost 7 --seconds 4

For rational numbers s = a/g, r and x let M(s, r, x) = N(1/(1/2 + s) + r + x), where N closes a tangle.
Undoing the clasp 1/2 inside is one crossing change. It turns M into the sum of K(s) = K(g, a) and N(r + x), and any
two two-bridge knots can be written like this. So if 2 changes undo M, then 3 undo the sum, and it fails
to add as soon as its parts need 4.

The known families for 3_1 and 5_1 come from s = -1/3 and s = -1/5 with r = 1/2, and 4_1 # 9_10 from s = -2/5 with r = 0.
See docs/families.md.
"""
import argparse
import csv
import gzip
import json
import pickle
import random
import re
import time
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd
from multiprocessing import Pool

import numpy as np
from spherogram import RationalTangle

from . import obstructions, table, walk
from .atlas import RESULTS
from .ball import pd_code, simplified
from .bounds15 import name_of
from .goeritz import circle_signature, signatures, surviving
from .search import as_regina, key_of, small_pairs
from .twobridge import has_u_one, same, signature_size

HALF = Fraction(1, 2)
OUT = RESULTS / "searches" / "search_clasp.jsonl"


def tangle(f):
    return RationalTangle(f.numerator, f.denominator)


def middle(s, r, x):
    """The link M(s, r, x)."""
    return ((tangle(HALF) + tangle(s)).invert() + tangle(r) + tangle(x)).numerator_closure()


def determinant(s, r, x):
    """Of M(s, r, x), without a diagram."""
    a = 1 / (HALF + s)
    return abs(((a + r + x) * a.denominator * r.denominator * x.denominator).numerator)


def partner(r, x):
    """(p, q) of the two-bridge knot N(r + x)."""
    b, m = r.numerator, r.denominator
    # c/d is a neighbour of b/m: b d - c m = 1.
    d = next(d for d in range(m + 1) if (b * d - 1) % m == 0) if m > 1 else 1
    c = (b * d - 1) // m
    p, q = b * x.denominator + m * x.numerator, c * x.denominator + d * x.numerator
    return (abs(p), (q if p > 0 else -q) % abs(p)) if p else (0, 1)


def lens_terms(p, q):
    """4p d(L(p, q)), as a list with the spin structure first (Ozsvath and Szabo, Proposition 4.8)."""
    @lru_cache(None)
    def d(p, q, i):
        if p == 1:
            return Fraction(0)
        return Fraction((2 * i + 1 - p - q) ** 2 - p * q, 4 * p * q) - d(q, p % q, i % q)
    spin = next(i for i in range(p) if (2 * i - (q - 1)) % p == 0)
    return [int(4 * p * d(p, q, (spin + j) % p)) for j in range(p)]


@lru_cache(None)
def at_least(p, q):
    """A lower bound for u(K(p, q)), at most 3: signature, Kanenobu-Murakami, and Owens' obstruction to 2 changes."""
    size = signature_size(p, q)
    if p == 1:
        return 0
    if size >= 6:
        return 3
    if size == 4 and p < 3000:  # it was 400 until 2026-12-26, which hid families with large members
        table = np.array(lens_terms(p, q % p), dtype=np.int64)
        if abs(table[0]) != 4 * p:
            raise AssertionError("the correction term does not match the signature")
        if table[0] > 0:
            table = -table
        return 3 if obstructions.table_excludes((p,), table, p, 2, 2) else 2
    return max(size // 2, 1 if has_u_one(p, q) else 2)


def jobs(fixed, largest, arms=(Fraction(0), HALF), reach=5):
    """(s, r, x) with K(s) of determinant `fixed`, where the parts need 4 changes. One of each mirror pair, simple s first.

    Partners have determinant up to `largest`, and |r + x| is from 1 to `reach` (from 1/2 if r is not 0). The r come from `arms`.
    """
    for a in sorted(range(-(fixed // 2), 3 * fixed // 2 + 1), key=abs):
        if gcd(a, fixed) != 1:
            continue
        need = 4 - at_least(fixed, a % fixed)
        for r in arms:
            for p in range(3, largest + 1, 2):
                for q in range(1, p + 1):
                    for sign in (1, -1):
                        x = Fraction(sign * p, r.denominator * q) - r
                        if x.denominator == q and abs(x + r) <= reach and at_least(*partner(r, x)) >= need:
                            yield Fraction(a, fixed), r, x


def run(job):
    s, r, x, seconds, seed = job
    random.seed(seed)
    begin = time.time()
    fixed, other = (s.denominator, s.numerator % s.denominator), partner(r, x)
    row = dict(s=str(s), r=str(r), x=str(x), fixed=fixed, partner=other, seconds=seconds, seed=seed, steps=None)
    link = middle(s, r, x)
    if len(link.link_components) > 1:
        return row | dict(result="link")
    link = min((simplified(link) for _ in range(4)), key=lambda k: len(k.crossings))
    pd = pd_code(link)
    row["crossings"] = len(pd)
    if len(pd) < 3:
        return row | dict(result="unknot", steps=[])
    if abs(int(signatures(pd, [()])[0])) > 4:
        return row | dict(result="signature")
    if len(link.deconnect_sum()) > 1:
        return row | dict(result="sum")
    steps = undo(pd, seconds, seed)
    return row | dict(result="hit" if steps else "nothing", steps=steps and [dict(start=pd)] + steps,
                      time=round(time.time() - begin, 1))


_single = {}  # HOMFLY key -> knots with at most 15 crossings and u = 1, see `load_single`


def load_single():
    """The knots with u = 1 up to 15 crossings, from bounds15.csv.gz. The first call builds table.py's table (5 minutes)."""
    saved = table.DATA / "single.pickle"
    if not saved.exists():
        with gzip.open(RESULTS / "bounds15.csv.gz", "rt") as file:
            single = {row["knot"] for row in csv.DictReader(file) if row["u_at_most"] == "1"}
        keys = {}
        for name, _, key in table.primes():
            if name in single:
                keys.setdefault(key, []).append(name)
        saved.write_bytes(pickle.dumps(keys))
    _single.update(pickle.loads(saved.read_bytes()))


def undo(pd, seconds, seed, changes=2):
    """Steps showing that u is at most `changes`, or None. After the walk, the knots N with at most 15 crossings are looked up in the table of u = 1.

    Different knots can share a key, so SnapPy has to name N before it counts.
    """
    steps, knots = walk.undo(pd, changes, seconds, seed, keep=1)
    if steps:
        return steps
    for big, i, after in knots:
        if len(after) <= 15:
            names = _single.get(table.key(as_regina(after)), ())
            if names and name_of(after) in names:
                return [dict(pd=big, change=i, after=after), dict(name=name_of(after), u=1)]
    return None


def places(first, second, reach=5):
    """(s, r, x) for the sum of two given two-bridge knots (p, q), up to mirror images, with the clasp on the first."""
    (g, a0), (p, q0) = first, second
    for a in range(-(g // 2), 3 * g // 2 + 1):
        if gcd(a, g) > 1 or not same(g, a % g, a0):
            continue
        for r in (Fraction(0), HALF):
            for q in range(1, p + 1):
                for sign in (1, -1):
                    x = Fraction(sign * p, r.denominator * q) - r
                    if x.denominator == q and abs(x + r) <= reach and same(p, partner(r, x)[1], q0):
                        yield Fraction(a, g), r, x


def two_bridge():
    """{name: (p, q)} from KnotInfo."""
    from database_knotinfo import link_list
    return {row["name"]: tuple(map(int, re.findall(r"\d+", row["two_bridge_notation"])))
            for row in link_list() if row.get("two_bridge_notation")}


def middles(job):
    """The different middle knots of one pair, with the clasp on either knot: rows for `run_middle`.

    In all known failures the middle knot has two crossings more than the sum, so larger ones are left out.
    """
    names, knots, seconds, seed, total = job
    size, found = sum(int(n.split("_")[0]) for n in names), {}
    for one, two in ((0, 1), (1, 0)):
        for s, r, x in places(knots[one], knots[two]):
            link = middle(s, r, x)
            if len(link.link_components) > 1:
                continue
            link = min((simplified(link) for _ in range(3)), key=lambda k: len(k.crossings))
            pd = pd_code(link)
            if 3 <= len(pd) <= size + 2 and abs(int(signatures(pd, [()])[0])) <= 2 * total - 4 and len(link.deconnect_sum()) == 1:
                if total == 3 and not surviving(pd, [()]):
                    continue
                found.setdefault(key_of(as_regina(pd)), dict(
                    changes=total - 2, pair=names, clasp_on=names[one], s=str(s), r=str(r), x=str(x), crossings=len(pd), pd=pd,
                    seconds=seconds, seed=seed))
    return list(found.values())


def crossing_number(p, q):
    """Of the two-bridge knot K(p, q): the sum of the positive continued fraction."""
    total, q = 0, q % p
    while q:
        total += p // q
        p, q = q, p % q
    return total


def two_bridge_knots(low, high):
    """One (p, q) for each two-bridge knot, up to mirror image, with low to high crossings."""
    found = set()

    def grow(entries, left):
        p, q = 1, 0
        for a in reversed(entries):
            p, q = a * p + q, p
        # The last entry of a positive continued fraction is taken to be at least 2.
        if entries and entries[-1] > 1 and p % 2 and low <= sum(entries) <= high:
            back = pow(q, -1, p)
            found.add((p, min(q % p, -q % p, back, p - back)))
        for a in range(1, left + 1):
            grow(entries + [a], left - a)

    grow([], high)
    return sorted(found, key=lambda k: (crossing_number(*k), k))


def middles_of(job):
    """Rows for `run_middle`: the clasp on the fixed knot, s from -1/2 to 0, two crossings more than the sum.

    With a seventh entry `best`, only that many middle knots of least determinant are kept. In the six known members of P and Q that were tried, it was the
    first or second.
    """
    name, knot, other, seconds, seed, total, *best = job
    size, found = crossing_number(*knot) + crossing_number(*other), {}
    for s, r, x in places(knot, other):
        if not -HALF < s < 0:
            continue
        link = middle(s, r, x)
        if len(link.link_components) > 1:
            continue
        link = min((simplified(link) for _ in range(2)), key=lambda k: len(k.crossings))
        pd = pd_code(link)
        if 3 <= len(pd) <= size + 2 and abs(int(signatures(pd, [()])[0])) <= 2 * total - 4 and len(link.deconnect_sum()) == 1:
            found.setdefault(key_of(as_regina(pd)), dict(
                changes=total - 2, pair=[name, list(other)], clasp_on=name, s=str(s), r=str(r), x=str(x), crossings=len(pd), pd=pd,
                seconds=seconds, seed=seed))
    if not best:
        return list(found.values())
    return sorted(found.values(), key=lambda row: determinant(*map(Fraction, (row["s"], row["r"], row["x"]))))[:best[0]]


def fractions(largest):
    """[(cost, f)] for the fractions 0 < f < 1 whose continued fraction adds up to 2 to `largest`."""
    found, row = [(2, HALF)], [HALF]
    for cost in range(3, largest + 1):  # adding 1 to the first or to a later entry
        row = [g for f in row for g in (f / (1 + f), 1 / (1 + f))]
        found += [(cost, f) for f in sorted(row)]
    return found


def bound_from_diagram(pd):
    """A lower bound for u: signature, and the tests for u = 1 of `surviving`."""
    size = abs(int(signatures(pd, [()])[0]))
    return max(size // 2, 0 if len(pd) < 3 else 1 if surviving(pd, [()]) else 2)


def middles_of_arms(job):
    """Rows for `run_middle` where the partner has three arms: N(r + x + y), or N(r + z + 1/(x + y)) if z is a number.

    In the known infinite families the free spot is where x + y is in the second form.
    """
    name, knot, need, r, x, y, z, seconds, seed, total = job
    rest = tangle(r) + (tangle(x) + tangle(y) if z is None else tangle(z) + (tangle(x) + tangle(y)).invert())
    closed = rest.numerator_closure()
    if len(closed.link_components) > 1:
        return []
    closed = min((simplified(closed) for _ in range(2)), key=lambda k: len(k.crossings))
    other = pd_code(closed)
    if len(other) < 3 or len(closed.deconnect_sum()) > 1 or bound_from_diagram(other) < need:
        return []
    found, (g, a0) = {}, knot
    for a in range(-(g // 2), 0):
        if gcd(a, g) > 1 or not (same(g, a % g, a0) or same(g, -a % g, a0)):
            continue
        link = ((tangle(HALF) + tangle(Fraction(a, g))).invert() + rest).numerator_closure()
        link = min((simplified(link) for _ in range(2)), key=lambda k: len(k.crossings))
        pd = pd_code(link)
        if len(pd) >= 3 and abs(int(signatures(pd, [()])[0])) <= 2 * total - 4 and len(link.deconnect_sum()) == 1:
            found.setdefault(key_of(as_regina(pd)), dict(
                changes=total - 2, pair=[name, [str(r), str(x), str(y), str(z)]], partner=other, clasp_on=name, s=f"{a}/{g}", r=str(r),
                x=[str(x), str(y), str(z)], crossings=len(pd), pd=pd, seconds=seconds, seed=seed))
    return list(found.values())


def run_middle(row):
    random.seed(row["seed"])
    begin = time.time()
    if circle_signature(row["pd"]) > 2 * row.get("changes", 2):
        return row | dict(method="circle signature", result="nothing", steps=None, time=round(time.time() - begin, 1))
    steps = undo(row["pd"], row["seconds"], row["seed"], row.get("changes", 2))
    return row | dict(method="walk", result="hit" if steps else "nothing", steps=steps, time=round(time.time() - begin, 1))


def search_all(args, make, work, out):
    """List the middle knots, undo them and write a row for each. Knots with a row from the same settings are skipped."""
    label = lambda row: json.dumps([row[k] for k in ("pair", "s", "r", "x", "changes", "seconds", "seed")])
    done = {label(json.loads(line)) for line in open(out)} if out.exists() else set()
    with Pool(args.workers, load_single) as pool, open(out, "a") as file:
        todo = [row for rows in pool.imap(make, work, chunksize=4) for row in rows if label(row) not in done]
        print(len(work), "pairs,", len(todo), "middle knots", flush=True)
        for row in pool.imap_unordered(run_middle, todo):
            del row["pd"]
            file.write(json.dumps(row) + "\n")
            file.flush()
            if row["result"] == "hit":
                print("hit", row["pair"], "s", row["s"], "r", row["r"], "x", row["x"], flush=True)


def one_knot(args):
    """A fixed two-bridge knot with every two-bridge partner in a range of crossings, if the parts need 4 changes."""
    knots = two_bridge()
    work = [(name, knots[name], other, args.seconds, args.seed, args.total) + ((args.best,) if args.best else ()) for name in args.knot
            for other in two_bridge_knots(*args.crossings) if at_least(*knots[name]) + at_least(*other) >= args.total]
    search_all(args, middles_of, work, OUT.with_name("search_clasp_knots.jsonl"))


def three_arms(args):
    """A fixed two-bridge knot with partners N(1/2 + x + y) or N(1/2 + z + 1/(x + y)), up to a total cost of the arms x and y."""
    knots, work = two_bridge(), []
    for name in args.arms_of:
        need = args.total - at_least(*knots[name])
        for (one, x), (two, y) in combinations_with_replacement(fractions(args.cost - 2), 2):
            if one + two <= args.cost:
                for twist in range(-3, 2):
                    for z in map(Fraction, range(-3, 3)) if args.nested else [None]:
                        work.append((name, knots[name], need, HALF, x, y + twist, z, args.seconds, args.seed, args.total))
    search_all(args, middles_of_arms, work, OUT.with_name("search_clasp_arms.jsonl"))


def small(args):
    """All undecided pairs of two-bridge knots with u sum --total. The signs are not told apart: check a hit by name."""
    knots = two_bridge()
    pairs = sorted({p[:2] for p in small_pairs(*args.small, args.total) if p[0] in knots and p[1] in knots})
    work = [(p, (knots[p[0]], knots[p[1]]), args.seconds, args.seed, args.total) for p in pairs]
    search_all(args, middles, work, OUT.with_name("search_clasp_small.jsonl"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixed", type=int, nargs="+", default=[3, 5, 7])
    parser.add_argument("--partner", type=int, default=60)
    parser.add_argument("--arms", type=Fraction, nargs="+", default=[Fraction(0), HALF])
    parser.add_argument("--seconds", type=float, default=4)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--count", action="store_true", help="only count the jobs")
    parser.add_argument("--small", type=int, nargs=2, metavar=("LOW", "HIGH"),
                        help="instead: undecided atlas pairs with this many crossings together")
    parser.add_argument("--knot", nargs="+", help="instead: these knots, with every two-bridge partner in --crossings")
    parser.add_argument("--best", type=int, help="with --knot: only this many middle knots of least determinant for each partner")
    parser.add_argument("--arms-of", nargs="+", help="instead: these knots, with partners of three arms, see --cost")
    parser.add_argument("--total", type=int, default=4, choices=(3, 4, 5), help="changes that the parts need, not with --fixed")
    parser.add_argument("--nested", action="store_true", help="the second form of `middles_of_arms`")
    parser.add_argument("--cost", type=int, default=7, help="most crossings of the two arms beside 1/2")
    parser.add_argument("--crossings", type=int, nargs=2, default=[11, 13], metavar=("LOW", "HIGH"))
    args = parser.parse_args()
    load_single()  # builds the table once, before the workers need it
    if args.knot or args.small or args.arms_of:
        (one_knot if args.knot else small if args.small else three_arms)(args)
        raise SystemExit
    todo = [(*job, args.seconds, args.seed) for g in args.fixed for job in jobs(g, args.partner, args.arms)]
    print(len(todo), "middle knots", flush=True)
    if not args.count:
        with Pool(args.workers, load_single) as pool, open(OUT, "a") as out:
            for row in pool.imap_unordered(run, todo):
                out.write(json.dumps(row) + "\n")
                out.flush()
                if row["result"] in ("hit", "unknot"):
                    print(row["result"], row["fixed"], row["partner"], "s", row["s"], "r", row["r"], "x", row["x"], flush=True)
