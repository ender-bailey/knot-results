"""Search for a partner K' with u(target # K') < u(target) + u(K').

    python -m knotknower.search 5_2
    python -m knotknower.search 4_1 --partners 9_10 --seeds 1 2 3 4     (a known case)
    python -m knotknower.search 5_2 --wide                    (partners with 11 to 13 crossings)
    python -m knotknower.search --small 6 14                  (atlas pairs with 6 to 14 crossings together)

If u(target) + u(K') = 4 and the sum fails to add, there is a chain

    target # K'  ->  M  ->  N  ->  unknot        (one crossing change per arrow)

A diagram has few useful crossings, so each knot is inflated at random, every
crossing is changed in turn, and only then is the result simplified. Done this
way, a knot has just a few hundred different neighbours that turn up often, and
seconds are enough to list them. So we list the prime M next to the sum, then the
N next to each M, and stop at an N with u <= 1. For a u sum of 3 the chain has
one arrow less. Results are told apart by HOMFLY polynomial.

A hit is an upper bound with every diagram saved. Finding no hit proves nothing.
Each finished run is saved, so the same command continues where it stopped.
Needs Regina.
"""
import argparse
import csv
import json
import random
import time
from itertools import permutations
from multiprocessing import Pool

import snappy

from .atlas import RESULTS, SEARCHES
from .diagrams import change_crossing, mirror
from .bounds import lower_bound
from .goeritz import signatures, surviving
from .knotinfo import load, unknotting_ranges
from .obstructions import excludes
from .published import is_trefoil, is_unknot, same_knot
from .simplify import reduced, regina

VERSION = 2  # raise it when a change lets the search find more, so that old runs are repeated
MAX_LOOKUP = 13
MAX_RESULT = 17  # crossings after one change and simplifying
LISTING = 10  # time to list the M next to a sum, as a multiple of the time per M
MIX = 8  # moves between tests when undoing M. Finds far more new N per second than 1


def pd_of(diagram):
    return [list(x) for x in diagram.PD_code(min_strand_index=1)]


# SnapPy numbers these as Rolfsen did. KnotInfo swaps two and drops the duplicate 10_162.
SNAPPY_NAMES = {"10_83": "10_86", "10_86": "10_83", "10_162": "10_161", "10_163": "10_162",
                "10_164": "10_163", "10_165": "10_164", "10_166": "10_165"}


def knotinfo_name(name):
    """KnotInfo's name for a knot that SnapPy names: K12a1135 -> 12a_1135."""
    if name in SNAPPY_NAMES:
        return SNAPPY_NAMES[name]
    if name[0] == "K" and ("a" in name or "n" in name):
        kind = "a" if "a" in name else "n"
        crossings, number = name[1:].split(kind)
        return f"{crossings}{kind}_{number}"
    return name


_seen_results = {}


def look_up(diagram, determinant):
    """(name, upper bound for u) of a diagram, or None if we cannot tell."""
    if not diagram.crossings:
        return "0_1", 0
    if len(diagram.crossings) > MAX_LOOKUP:
        return None
    key = canonical(pd_of(diagram))
    if key not in _seen_results:
        _seen_results[key] = _look_up(diagram, determinant)
    return _seen_results[key]


def _look_up(diagram, determinant):
    try:
        names = [m.name() for m in diagram.exterior().identify()]
    except RuntimeError:
        names = []
    for name in map(knotinfo_name, names):
        if name in unknotting_ranges():
            return name, unknotting_ranges()[name][1]
    return ("0_1", 0) if determinant == 1 and is_unknot(diagram) else None


def candidates(target):
    """Undecided pairs from results/pairs.csv: (partner, relative sign, sum of u)."""
    out = []
    with open(RESULTS / "pairs.csv") as f:
        for p in csv.DictReader(f):
            names = [p["knot1"], p["knot2"]]
            if target in names and p["status"] in ("undecided", "fails"):
                names.remove(target)
                out.append((names[0], -1 if p["mirror2"] == "yes" else 1, int(p["sum_of_u"])))
    return out


def small_pairs(low, high, total=4):
    """Undecided pairs with this u sum and low to high crossings together, smallest first."""
    crossings = lambda name: int(name.split("_")[0])
    with open(RESULTS / "pairs.csv") as f:
        pairs = [(p["knot1"], p["knot2"], -1 if p["mirror2"] == "yes" else 1, int(p["sum_of_u"]))
                 for p in csv.DictReader(f) if p["status"] == "undecided" and p["sum_of_u"] == str(total)]
    size = lambda p: crossings(p[0]) + crossings(p[1])
    return sorted((p for p in pairs if low <= size(p) <= high), key=lambda p: (size(p), p))


def plain_sum(target, partner, sign):
    """A PD code of target # partner, with the partner mirrored if sign is -1."""
    knots = load(13)
    second = knots[partner].pd if sign == 1 else mirror(knots[partner].pd)
    return pd_of(snappy.Link([list(x) for x in knots[target].pd]).connected_sum(
        snappy.Link([list(x) for x in second])))


def canonical(pd):
    """The same tuple for the same diagram, whichever edge is numbered 1."""
    n = 2 * len(pd)
    return min(tuple(sorted(tuple((e - 1 + shift) % n for e in x) for x in pd)) for shift in range(n))


def one_change_from_unknot(pd):
    """A crossing whose change gives the unknot, or None."""
    for i, (_, d) in _singles(pd):
        if d == 1:
            new = reduced(change_crossing(pd, i))
            if len(new) < 3 or is_unknot(snappy.Link(new)):
                return i
    return None


def _singles(pd):
    return [(s[0], (s, d)) for s, d in surviving(pd, [(i,) for i in range(len(pd))])]


def prove_at_most_one(pd):
    """Steps showing u <= 1, or None."""
    if len(pd) < 3:
        return [dict(pd=pd, name="0_1", u=0)]
    i = one_change_from_unknot(pd)
    if i is not None:
        return [dict(pd=pd, change=i, after=change_crossing(pd, i)), dict(name="0_1", u=0)]
    try:
        names = [m.name() for m in snappy.Link(pd).exterior().identify()]
    except RuntimeError:
        names = []
    for name in map(knotinfo_name, names):
        if unknotting_ranges().get(name, (9, 9))[1] <= 1:
            return [dict(pd=pd, name=name, u=unknotting_ranges()[name][1])]
    return None


def key_of(diagram):
    """The HOMFLY polynomial of a Regina link, the same for a knot and its mirror."""
    p = diagram.homflyAZ()
    q = type(p)(p)
    q.invertX()  # the mirror image
    return min(str(p), str(q))


UNKNOT = "1"  # its key


def as_regina(pd):
    return regina.Link.fromPD([tuple(x) for x in pd])


def _face(arc, forward):
    """The arcs around the face on our left as we walk along arc: [(arc, side)].

    Arcs are named by the strand they leave, and side is 0 for left, 1 for right,
    as in Regina's Reidemeister moves.
    """
    face, at, ahead = [], arc, forward
    while True:
        face.append((at, 0 if ahead else 1))
        here = at.next() if ahead else at
        crossing, upper = here.crossing(), here.strand()
        # The other strand crosses from right to left if we are on top of a
        # positive crossing. Each of "below", "negative" and "backwards" flips it.
        ahead = ((crossing.sign() > 0) == (upper == 1)) == ahead
        at = crossing.strand(1 - upper)
        if not ahead:
            at = at.prev()
        if at == arc and ahead == forward:
            return face


def inflate(diagram, steps, rng, tries=60):
    """Random Reidemeister moves that never remove a crossing, with at most `tries` tries at a third move. Changes the diagram."""
    random = rng.random
    for _ in range(steps):
        kind, size = random(), diagram.size()
        if kind < 0.35:
            arc = diagram.crossing(int(random() * size)).strand(random() < 0.5)
            if kind < 0.05:
                diagram.r1(arc, int(random() < 0.5), 1 if random() < 0.5 else -1)
                continue
            face = _face(arc, random() < 0.5)
            other = int(random() * len(face))
            if other:
                first, second = (face[0], face[other]) if random() < 0.5 else (face[other], face[0])
                diagram.r2(*first, *second)
        else:
            for _ in range(tries):
                if diagram.r3(diagram.crossing(int(random() * size)).strand(random() < 0.5), int(random() < 0.5)):
                    break


def _pd_with_crossing(diagram, i):
    """The PD code, and where crossing i sits in it. Regina reorders crossings."""
    pd = [list(x) for x in diagram.pdData()]
    changed = regina.Link(diagram)
    changed.change(changed.crossing(i))
    wanted = changed.sig(False, True)  # tells mirror images apart
    return pd, next(j for j in range(len(pd))
                    if as_regina(change_crossing(pd, j)).sig(False, True) == wanted)


def neighbours(start, seconds, rng, largest=MAX_RESULT, mix=1, cap=20, tries=60):
    """Yield (big diagram, crossing, result, key), once per key.

    The result is a Regina link one crossing change from the knot of `start`,
    with at most `largest` crossings after simplifying. The diagram is moved `mix`
    times between tests and starts afresh if it stays above `cap` crossings.
    """
    start = as_regina(start)
    base, stop, seen, keys = start, time.time() + seconds, set(), set()
    while time.time() < stop:
        big = regina.Link(base)
        for _ in range(mix - 1):
            inflate(big, rng.randint(10, 40), rng, tries)
            big.simplify()
            if not 3 <= big.size() <= cap:
                big = regina.Link(start)
        inflate(big, rng.randint(10, 40), rng, tries)
        for i in range(big.size()):
            m = regina.Link(big)
            m.change(m.crossing(i))
            m.simplify()
            if m.size() > largest or m.sig() in seen:
                continue
            seen.add(m.sig())
            key = key_of(m)
            if key not in keys:
                keys.add(key)
                yield *_pd_with_crossing(big, i), m, key
        big.simplify()
        base = big if 3 <= big.size() <= cap else start


def table_diagram(name):
    """KnotInfo's PD code. Do not ask SnapPy: some of its names mean other knots."""
    return [list(x) for x in load(13)[name].pd]


_u_one = {}


def load_u_one():
    """HOMFLY key -> knots that KnotInfo lists with u = 1."""
    for name, (_, high) in unknotting_ranges().items():
        if high == 1:
            _u_one.setdefault(key_of(as_regina(table_diagram(name))), []).append(name)


def at_most_one(pd, key):
    """Steps showing u <= 1, or None."""
    for name in _u_one.get(key, ()):
        if same_knot(snappy.Link(pd), snappy.Link(table_diagram(name)), tries=5):
            return [dict(pd=pd, name=name, u=1)]
    # The trefoil is not hyperbolic, so same_knot() cannot find it.
    if (len(pd) > MAX_LOOKUP or key in _u_one) and surviving(pd, [()]):
        i = one_change_from_unknot(pd)
        if i is not None:
            return [dict(pd=pd, change=i, after=change_crossing(pd, i)), dict(name="0_1", u=0)]
    return None


def undo_pieces(pieces):
    """The last step for a sum of knots with u = 1, or None. `pieces` are SnapPy links."""
    found = []
    for piece in pieces:
        pd = [list(x) for x in piece.PD_code(min_strand_index=1)]
        steps = at_most_one(pd, key_of(as_regina(pd)))
        if steps is None:
            return None
        found.append(steps)
    return [dict(name="sum", pieces=found, u=len(found))]


def undo(pd, budget, seconds, rng):
    """Steps showing u <= budget (1 or 2), or None."""
    if budget == 1 and not surviving(pd, [()]):
        return None
    for big, i, m, key in neighbours(pd, seconds, rng, mix=MIX, cap=30):
        after = [list(x) for x in m.pdData()]
        # Regina leaves some diagrams of the unknot with crossings.
        if len(after) >= 3 and key == UNKNOT and is_unknot(snappy.Link(after)):
            after = []
        if len(after) < 3:
            rest = [dict(name="0_1", u=0)]
        else:
            rest = at_most_one(after, key) if budget == 2 else None
        if rest:
            return [dict(pd=big, change=i, after=after)] + rest
    return None


def search_pair(job):
    """Look for u(target # partner) <= total - 1. Returns a result row."""
    target, partner, sign, total, seconds, seed = job
    rng, begin = random.Random(seed), time.time()
    random.seed(seed)  # spherogram draws from the global generator
    row = dict(target=target, partner=partner, sign=sign, sum_of_u=total, seconds=seconds, seed=seed,
               listing=LISTING * seconds, mix=MIX, version=VERSION)
    start = plain_sum(target, partner, sign)
    # Most M are a little larger than the sum. A fixed limit would hide them all.
    found = list(neighbours(start, LISTING * seconds, rng, max(MAX_RESULT, len(start) + 2)))
    tested = 0
    for big, i, m, key in sorted(found, key=lambda x: x[2].size()):
        pd = [list(x) for x in m.pdData()]
        if len(pd) < 3 or abs(int(signatures(pd, [()])[0])) > 2 * (total - 2):
            continue
        pieces = snappy.Link(pd).deconnect_sum()
        if len(pieces) > 1:
            # Only sums of knots with u = 1. The atlas deals with A' # B and A # B'.
            steps = undo_pieces(pieces) if len(pieces) <= total - 2 else None
        else:
            tested += 1
            steps = undo(pd, total - 2, seconds, rng)
        if steps:
            return row | dict(neighbours=len(found), tested=tested, time=round(time.time() - begin),
                              steps=[dict(pd=big, change=i, after=pd)] + steps)
    return row | dict(neighbours=len(found), tested=tested, time=round(time.time() - begin), steps=None)


def same(a, b):
    """Like same_knot(), but also for the unknot and the trefoil."""
    for test in (is_unknot, is_trefoil):
        if test(a):
            return test(b)
    return same_knot(a, b)


def same_sum(diagram, pieces, tries=200):
    """Is it the sum of these knots? Up to mirror images of the pieces."""
    for _ in range(tries):
        d = diagram.copy()
        d.simplify("global")
        found = d.deconnect_sum()
        if len(found) == len(pieces):
            return any(all(map(same, found, order)) for order in permutations(pieces))
        diagram = diagram.copy()
        diagram.backtrack(20)
    return False


def verify_one(steps):
    """Check the steps of at_most_one()."""
    if len(steps) == 1:
        assert same_knot(snappy.Link(steps[0]["pd"]), snappy.Link(table_diagram(steps[0]["name"])))
        assert unknotting_ranges()[steps[0]["name"]][1] == 1
    else:
        assert is_unknot(snappy.Link(change_crossing(steps[0]["pd"], steps[0]["change"])))


def verify(row):
    """Re-check a hit from its saved diagrams, without Regina. Raises if a step fails."""
    from .atlas import flip
    from .published import summands
    if load(13)[row["partner"]].crossings <= 10:  # summands() cannot name larger knots
        names = summands(snappy.Link(row["steps"][0]["pd"]))
        want = tuple(sorted([(row["target"], 1), (row["partner"], row["sign"])]))
        # flip() leaves amphichiral knots alone, so compare up to mirror image.
        assert names in (want, tuple(sorted(map(flip, want)))), f"summands are {names}"
    changes = 0
    for step, following in zip(row["steps"], row["steps"][1:]):
        if "change" in step:
            changes += 1
            new = snappy.Link(change_crossing(step["pd"], step["change"]))
            if "pieces" in following:
                assert same_sum(new, [snappy.Link(p[0]["pd"]) for p in following["pieces"]])
            else:
                assert is_unknot(new) if len(step["after"]) < 3 else same(new, snappy.Link(step["after"]))
        if "pd" in following and "after" in step:
            assert same(snappy.Link(step["after"]), snappy.Link(following["pd"]))
    last = row["steps"][-1]
    if "pieces" in last:
        for steps in last["pieces"]:
            verify_one(steps)
    elif last["name"] == "0_1":
        assert "after" not in step or is_unknot(new)
    else:
        assert same_knot(snappy.Link(last["pd"]), snappy.Link(table_diagram(last["name"])))
        assert unknotting_ranges()[last["name"]][1] == last["u"]
    assert changes + last["u"] < row["sum_of_u"]
    return changes + last["u"]


def wide_candidates(target):
    """Partners with 11 to 13 crossings and known u, where our bounds allow a failure.

    Alternating partners with u = 3 come first, and among them the pairs with the
    smallest total signature. The known partners of 3_1 and 4_1 have u = 3 and
    signature +-4, never with the same sign as the other summand.
    """
    knots, out = load(13), []
    alternating = lambda name: "a" in name
    for k in knots.values():
        if k.crossings > 10 and k.u_known and k.u_low in (2, 3) and knots[target].u_low == 1:
            total = 1 + k.u_low
            for sign in (1,) if k.amphichiral or knots[target].amphichiral else (1, -1):
                pair = (knots[target], 1), (k, sign)
                # Correction terms for nonalternating knots stop at 10 crossings.
                if lower_bound(*pair)[0] < total and not (alternating(k.name) and excludes(pair, total - 1)):
                    out.append((k.name, sign, total))
    total_signature = lambda x: abs(knots[target].signature + x[1] * knots[x[0]].signature)
    return sorted(out, key=lambda x: (-x[2], not alternating(x[0]), total_signature(x), x))


def saved_rows(path):
    """Rows of a results file that may end in a half-written line."""
    rows = []
    for line in path.read_text().splitlines() if path.exists() else ():
        try:
            rows.append(json.loads(line))
        except ValueError:
            pass
    return rows


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("target", nargs="?")
    ap.add_argument("--small", type=int, nargs=2, metavar=("LOW", "HIGH"),
                    help="instead of a target: atlas pairs with u sum 4 and this many crossings together")
    ap.add_argument("--partners", nargs="*", help="only these partners")
    ap.add_argument("--wide", action="store_true", help="partners with 11 to 13 crossings")
    ap.add_argument("--covered", nargs="*", default=[], metavar="FILE",
                    help="skip pairs that this version has run in these files of results/searches")
    ap.add_argument("--limit", type=int, help="only the first pairs; --wide lists the likeliest first")
    ap.add_argument("--sum", type=int, choices=(3, 4), help="only pairs with this u sum")
    ap.add_argument("--seconds", type=float, default=2, help="per knot M; ten times this to list the M")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--seeds", type=int, nargs="+", default=[1])
    args = ap.parse_args()
    if bool(args.target) == bool(args.small):
        ap.error("give either a target or --small")
    if args.small:
        out, pairs = SEARCHES / "search_small.jsonl", small_pairs(*args.small)
    else:
        out = SEARCHES / f"search_{args.target}{'_wide' if args.wide else ''}.jsonl"
        pairs = [(args.target, *p) for p in (wide_candidates if args.wide else candidates)(args.target)]
    if args.partners:
        pairs = [p for p in pairs if p[1] in args.partners]
    if args.sum:
        pairs = [p for p in pairs if p[3] == args.sum]
    covered = {(r["target"], r["partner"], r["sign"]) for name in args.covered
               for r in saved_rows(SEARCHES / name) if r.get("version") == VERSION}
    pairs = [p for p in pairs if p[:3] not in covered][:args.limit]
    done = {(r["target"], r["partner"], r["sign"], r["seconds"], r["seed"]) for r in saved_rows(out)
            if r.get("listing") == LISTING * r["seconds"] and r.get("mix") == MIX and r.get("version") == VERSION}
    jobs = [(*p, args.seconds, seed) for seed in args.seeds for p in pairs
            if p[3] in (3, 4) and (*p[:3], args.seconds, seed) not in done]
    print(f"{len(pairs)} pairs that might fail, {sum(p[3] > 4 for p in pairs)} skipped because "
          f"their u sum is above 4, {len(jobs)} runs to do", flush=True)
    hits = 0
    with Pool(args.jobs, load_u_one) as pool, open(out, "a", newline="\n") as f:
        for row in pool.imap_unordered(search_pair, jobs):
            f.write(json.dumps(row) + "\n")
            f.flush()
            if row["steps"]:
                hits += 1
                verify(row)
                print("HIT", row["target"], row["partner"], row["sign"], f"u <= {row['sum_of_u'] - 1}",
                      [s.get("name") for s in row["steps"]], f"{row['time']}s", flush=True)
    print(f"{len(jobs)} runs, {hits} hits. Results in {out.name}")
