"""Infinite families from one search: a middle knot with a sealed spot that can hold any tangle.

Take a family of sums from the formula in `clasp.py`: the clasp on K(s), and x = x(n) with a row of n twists innermost. In
M(s, r, x(n)) the row is one crossing, and `walk.cpp` is told never to touch it. Two changes that leave only the
closed spot then work for every tangle X there, and with the clasp they undo K(s) # N(r + x(X)) down to the closure D(X).

    python -m knotknower.spot --s -1/5 --r 1/2 --x 31 -11 14 -5 --sign -1      (the family P with 5_1)

`--x A B C D --sign e` stands for x(n) = e (An + B)/(Cn + D). A find becomes a certificate for `family.py` and `ball.py`.
"""
import argparse
import json
import time
from fractions import Fraction
from functools import lru_cache
from math import gcd, inf
from multiprocessing import Pool
from pathlib import Path

import snappy
from spherogram import Crossing, IntegerTangle

from . import ball, family, walk
from .ball import pd_code
from .clasp import HALF, OUT, at_least, determinant, middle, partner, tangle, two_bridge
from .diagrams import change_crossing
from .goeritz import circle_signature, signatures
from .search import as_regina, key_of
from .twist import twisted
from .twobridge import same


def entries(a, b, c, d, sign=1):
    """([c0, c1, ...], e, k) with sign (an + b)/(cn + d) = c0 + 1/(c1 + 1/(... + 1/(en + k)))."""
    if abs(a * d - b * c) != 1:
        raise ValueError("needs determinant 1 or -1")
    a, b, out = sign * a, sign * b, []
    while c:
        q = int(Fraction(a, c))  # towards 0, so that all entries have the same sign
        out.append(q)
        a, b, c, d = c, d, a - q * c, b - q * d
    return out, a * d, b * d  # what is left is (an + b)/d with a, d = +-1


def part(r, x):
    """(p, q) of the two-bridge knot N(r + x), or K(x) if r is None."""
    return (x.denominator, x.numerator % x.denominator) if r is None else partner(r, x)


def closed(r, t):
    """The same as a link, for a tangle t, with the mirror image that is in the sum (`invert` mirrors the tangle)."""
    return t.invert().numerator_closure() if r is None else (tangle(r) + t).numerator_closure()


def spare(r, x):
    """0, or 1 if `part(r, x)` with an odd row is a link: then a second crossing stays beside the spot."""
    return 1 - part(r, value(x, x[1] * (5 - x[2])))[0] % 2


def marked(r, x):
    """The tangle x with one crossing, labelled "spot", where its row is, and `spare(r, x)` crossings beside it."""
    spot = IntegerTangle(1)
    next(c for c in spot.crossings if isinstance(c, Crossing)).label = "spot"
    if spare(r, x):
        spot = spot + IntegerTangle(1)
    for c in reversed(x[0]):
        spot = spot.invert() + IntegerTangle(c)
    return spot


def diagram(s, r, x):
    """(PD code of M, clasp crossing, sealed crossing, axis, n), where the spot holds the row that x has for this n.

    Changing the clasp crossing gives a diagram of the sum. The family can also be in s, and then x is a number.
    """
    in_s = isinstance(x, Fraction)
    family, beside = (s, None) if in_s else (x, r)
    tangles = (marked(None, s), tangle(x)) if in_s else (tangle(s), marked(r, x))
    knot = (lambda y: middle(y, r, x)) if in_s else (lambda y: middle(s, r, y))
    more = spare(beside, family)
    clasp = tangle(HALF)
    next(c for c in clasp.crossings if isinstance(c, Crossing)).label = "clasp"
    link = ((clasp + tangles[0]).invert() + tangle(r) + tangles[1]).numerator_closure()
    labels = [c.label for c in link.crossings]
    pd, at = pd_code(link), labels.index("spot")
    return pd, labels.index("clasp"), at, axis_of(pd, at, knot, family, more), family[1] * (1 + more - family[2])


def axis_of(pd, at, knot, x, more):
    """Along which axis crossing `at` stands for the row of x (less `more` crossings), by comparing with `knot` of two members."""
    rows = {m: key_of(as_regina(pd_code(knot(value(x, x[1] * (m + more - x[2])))))) for m in (3, -3)}
    for axis in (0, 1):
        codes = {m: twisted(pd, at, m, axis) for m in rows}
        if all(codes[m] and key_of(as_regina(codes[m])) == rows[m] for m in rows):
            return axis
    raise AssertionError("the spot does not behave like the row")


def value(x, n):
    outer, e, k = x
    f = Fraction(e * n + k)
    for c in reversed(outer):
        f = Fraction(c) if f is None else c + 1 / f if f else None  # None stands for infinity
    return f


def show(x):
    """A number as text, or a family as [outer entries, e, k]."""
    return str(x) if isinstance(x, Fraction) else [*x]


def certificate(s, r, x, seconds=10, seed=1):
    """A certificate for the family K(s) # N(r + x(X)) with 3 changes, or None if the search finds nothing."""
    pd, clasp, at, axis, n = diagram(s, r, x)
    steps, _ = walk.walk(pd, 2, seconds, seed, sealed=at, axis=axis)
    if not steps or len(steps) != 2:
        return None
    in_s = isinstance(x, Fraction)
    family, beside = (s, None) if in_s else (x, r)
    partner = closed(beside, marked(beside, family))
    code, spot = pd_code(partner), [c.label for c in partner.crossings].index("spot")
    turn = axis_of(code, spot, lambda y: closed(beside, tangle(y)), family, spare(beside, family))
    fixed = closed(r, tangle(x)) if in_s else closed(None, tangle(s))
    fixed.simplify("global")
    stages = [dict(pd=change_crossing(pd, clasp), twist=at, axis=axis, change=clasp)]
    stages += [dict(pd=d, twist=sealed, axis=a, change=i) for d, i, sealed, a in steps]
    return dict(
        claim=f"3 changes undo K(s) # N({r} + x) down to D(X), for every tangle X in the free spot, s = {show(s)}, x = {show(x)}",
        labels=dict(upper_bound="computed by knotknower/spot.py",
                    checked="knotknower/family.py for rows of twists, knotknower/ball.py for all tangles"),
        conventions="crossing [a,b,c,d]: under strand a -> c, counterclockwise. 'twist' is the crossing that stands for the free spot, a "
                    "row of m crossings along 'axis', as in twist.twisted. 'change' is the crossing to change.",
        formula=dict(s=show(s), r=str(r), x=show(x), n_at_one_crossing=n),
        versions=dict(snappy=snappy.__version__),
        fixed=f"N({r} + {x})" if in_s else f"K({s})", fixed_pd=pd_code(fixed),
        partner=dict(pd=code, twist=spot, axis=turn), stages=stages)


def rows(cost):
    """Every x as from `entries` with outer entries of one sign that add up to `cost`, the row of n twists innermost.

    Outer entries that end in 1 are left out: c + 1/(1 + 1/X) = (c + 1) - 1/(1 + X), the same family with another spot.
    """
    def split(left, first):
        if not left:
            yield []
        for c in range(1 if not first else 0, left + 1):
            yield from ([c] + rest for rest in split(left - c, False))
    for outer in split(cost, True):
        if outer and (len(outer) == 1 or outer[-1] > 1):
            for sign in (1, -1):
                yield [sign * c for c in outer], sign, 0


def candidates(knot, r, costs, total):
    """(s, r, x) of the families with K(s) = knot, a two-bridge partner, and a member whose parts are known to need `total`."""
    g, a0 = knot
    need = total - at_least(g, a0)
    for a in range(-(g // 2), 0):
        if gcd(a, g) > 1 or not same(g, a % g, a0):
            continue
        for x in (x for cost in range(costs[0], costs[1] + 1) for x in rows(cost)):
            if member_bound(r, x) >= need:
                yield Fraction(a, g), r, x


def candidates_in_s(knot, r, costs, total, reach=5):
    """The same with N(r + x) = knot, and the family in s between -1/2 and 0."""
    p, q0 = knot
    need, places = total - at_least(p, q0), []
    for q in range(1, p + 1):
        for sign in (1, -1):
            x = Fraction(sign * p, r.denominator * q) - r
            if x.denominator == q and abs(x + r) <= reach and same(p, partner(r, x)[1], q0):
                places.append(x)
    for cost in range(costs[0], costs[1] + 1):
        for s in rows(cost):
            if s[1] == -1 and s[0][0] == 0 and (len(s[0]) == 1 or s[0][1] < -1) and member_bound(None, s) >= need:
                yield from ((s, r, x) for x in places)


def ratio(s, r, x):
    """det M / det of the sum, for a long row. Known families: 0.57 and 0.47 for 5_1, 0.41 for 4_1, 0.21 for 3_1."""
    s, x = (y if isinstance(y, Fraction) else value((y[0], y[1], 0), 10 ** 9) for y in (s, x))
    total = s.denominator * partner(r, x)[0]
    return determinant(s, r, x) / total if total else inf


@lru_cache(None)
def bound_of(r, outer, e, k):
    best = 0
    for n in range(-7, 8):
        x = value((outer, e, k), n)
        if x is not None:
            p, q = part(r, x)
            if p % 2:
                best = max(best, at_least(p, q))
    return best


def member_bound(r, x):
    """The largest known lower bound for u(N(r + x(n))), or u(K(x(n))) if r is None, with |n| <= 7."""
    return bound_of(r, tuple(x[0]), x[1], x[2])


def try_family(job):
    """A row for the results file. "skipped" says why no search was made."""
    name, s, r, x, total, seconds, seed = job
    row = dict(knot=name, s=show(s), r=str(r), x=show(x), total=total, seconds=seconds, seed=seed)
    try:
        pd, clasp, at, axis, n = diagram(s, r, x)
    except (AssertionError, ValueError) as problem:
        return row | dict(result="skipped", why=str(problem))
    for m in (-4, -3, 3, 4):
        code = twisted(pd, at, m, axis)
        if code and abs(int(signatures(code, [()])[0])) > 2 * (total - 2):
            return row | dict(result="skipped", why="signature of a middle knot")
    for m in (-6, 6, -5, 5):
        code = twisted(pd, at, m, axis)
        if code and circle_signature(code) > 2 * (total - 2):
            return row | dict(result="skipped", why="circle signature of a middle knot")
    begin = time.time()
    steps, _ = walk.walk(pd, total - 2, seconds, seed, sealed=at, axis=axis)
    return row | dict(result="hit" if steps else "nothing", crossings=len(pd), time=round(time.time() - begin, 1))


def sweep(args):
    knots = two_bridge()
    work = [(name, s, r, x, args.total, args.seconds, args.seed) for name in args.sweep for r in args.arms
            for s, r, x in (candidates_in_s if args.in_s else candidates)(knots[name], r, args.cost, args.total)]
    work = sorted((job for job in work if ratio(*job[1:4]) <= args.ratio), key=lambda job: ratio(*job[1:4]))
    print(len(work), "families", flush=True)
    if args.count:
        return
    out = Path(args.out) if args.out else OUT.with_name("search_spot.jsonl")
    label = lambda row: json.dumps([row[k] for k in ("knot", "s", "r", "x", "total", "seconds", "seed")])
    done = {label(json.loads(line)) for line in open(out)} if out.exists() else set()
    work = [job for job in work if json.dumps([job[0], show(job[1]), str(job[2]), show(job[3]), *job[4:]]) not in done]
    with Pool(args.workers) as pool, open(out, "a", newline="\n") as file:
        for row in pool.imap_unordered(try_family, work, chunksize=4):
            file.write(json.dumps(row) + "\n")
            file.flush()
            if row["result"] == "hit":
                print("hit", row["knot"], "s", row["s"], "r", row["r"], "x", row["x"], row["time"], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--s", type=Fraction)
    parser.add_argument("--r", type=Fraction)
    parser.add_argument("--x", type=int, nargs=4, metavar=tuple("ABCD"))
    parser.add_argument("--sign", type=int, default=1, choices=(1, -1))
    parser.add_argument("--seconds", type=float, default=20)
    parser.add_argument("--out", help="write the certificate here")
    parser.add_argument("--sweep", nargs="+", help="instead: search families of these knots")
    parser.add_argument("--in-s", action="store_true", help="with --sweep: the clasp is on the family, not on the fixed knot")
    parser.add_argument("--arms", type=Fraction, nargs="+", default=[Fraction(0), HALF], help="the r of --sweep")
    parser.add_argument("--cost", type=int, nargs=2, default=(2, 11), help="crossings of x outside the spot in --sweep")
    parser.add_argument("--ratio", type=float, default=inf, help="only families up to this `ratio`; the lowest always come first")
    parser.add_argument("--total", type=int, default=4)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--count", action="store_true", help="only count the families")
    args = parser.parse_args()
    if args.sweep:
        sweep(args)
        raise SystemExit
    found = certificate(args.s, args.r, entries(*args.x, args.sign), args.seconds)
    if found is None:
        raise SystemExit("nothing found")
    print(found["claim"])
    print("checked for rows of twists:", family.check(found), "changes")
    print("checked for every tangle:", ball.check(found))
    if args.out:
        with open(args.out, "w", newline="\n") as file:
            file.write(json.dumps(found, separators=(",", ":")) + "\n")
