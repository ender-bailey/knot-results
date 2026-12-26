"""Twist known failures of additivity and look for new ones.

    python -m knotknower.twist --rounds 40 --avoid 4_1 5_1
    python -m knotknower.twist --check results/certificates/sum_3_1_12a_763.json

Every known failure comes with a chain  sum -> M -> N -> unknot  of crossing
changes. Dranowski, Kabkov and Tubbenhauer turned single examples into infinite
families by adding twists to one crossing that all the changes avoid. We try
this at every crossing of many diagrams of the sum:

1. Take a diagram of the sum with a crossing whose change gives a good M.
2. Replace another crossing by a row of m crossings. Keep the result when it is
   again a sum of two knots.
3. Its M is the twisted M. Undo that with the usual search.

The control is the published family: twisting 4_1 # 9_10 must give 4_1 # 13a_2290.
"""
import argparse
import csv
import json
import random
import time
from multiprocessing import Pool
from pathlib import Path

import snappy
from knot_floer_homology import pd_to_hfk

from .atlas import RESULTS, SEARCHES
from .diagrams import change_crossing, mirror
from .goeritz import signatures
from .knotinfo import Knot, load, unknotting_ranges
from .obstructions import _colourings, _det, excludes
from .published import SEQUENCES, is_unknot, link, same_knot
from .search import (as_regina, inflate, key_of, knotinfo_name, load_u_one, pd_of, plain_sum,
                     saved_rows, table_diagram, undo, undo_pieces, same, one_change_from_unknot, same_sum, verify_one)
from .simplify import regina

# Trefoil example of Dranowski, Kabkov and Tubbenhauer (arXiv:2611.29233): diagram A
# and its first change, from code/seed_pd.json in their public domain repository.
TREFOIL = ([
     [33, 31, 34, 30], [31, 8, 32, 9], [7, 32, 8, 33], [13, 35, 14, 34], [28, 36, 29, 35],
     [36, 18, 37, 17], [18, 38, 19, 37], [26, 4, 27, 3], [4, 28, 5, 27], [12, 5, 13, 6],
     [9, 7, 10, 6], [10, 15, 11, 16], [16, 11, 17, 12], [14, 29, 15, 30], [2, 20, 3, 19],
     [20, 25, 21, 26], [24, 21, 25, 22], [38, 24, 1, 23], [22, 2, 23, 1]], 9)
MAX_DETERMINANT = 4000  # correction terms of larger sums take gigabytes
FIXED = 7000  # rounds from this number on use the search with its two fixes
TWISTS = [m for m in range(-6, 7) if m not in (-1, 1)]


def relabel(crossings):
    """A proper PD code from crossings whose labels only say which ends are joined.

    Crossings keep their order. Corner 0 of each may be either end of the under
    strand. Returns None if this is a link with several components.
    """
    ends = {}
    for i, x in enumerate(crossings):
        for corner, label in enumerate(x):
            ends.setdefault(label, []).append((i, corner))
    new, start = [[0] * 4 for _ in crossings], [None] * len(crossings)
    at, total = (0, 0), 2 * len(crossings)
    for edge in range(1, total + 1):
        i, corner = at
        if new[i][corner]:
            return None
        if corner % 2 == 0:
            start[i] = corner
        out = (corner + 2) % 4
        new[i][corner], new[i][out] = edge, edge % total + 1
        a, b = ends[crossings[i][out]]
        at = b if a == (i, out) else a
    if at != (0, 0):
        return None
    return [x[s:] + x[:s] for x, s in zip(new, start)]


def twisted(pd, x, m, axis):
    """Replace crossing x by |m| crossings in a row, along one of two axes.

    m = 1 changes nothing and m = -1 changes the crossing. The first |m| = 0 case
    smooths it. Crossings other than x keep their index, and the row replaces x
    and is added at the end. None if the result is not a knot.
    """
    fresh = 2 * len(pd) + 10
    corners = pd[x][axis:] + pd[x][:axis]  # ends in order sw, se, ne, nw for the chosen axis
    sw, se, ne, nw = corners
    under = axis if m > 0 else 1 - axis  # which diagonal of the row is the under strand
    rest = [list(c) for c in pd]
    if m == 0:
        swap = {se: sw, ne: nw}
        if len({sw, se, ne, nw}) < 4:
            return None
        rest = [[swap.get(e, e) for e in c] for i, c in enumerate(rest) if i != x]
        return relabel(rest) if rest else None
    row = []
    for j in range(abs(m)):
        left = (sw, nw) if j == 0 else (fresh + 2 * j, fresh + 2 * j + 1)
        right = (se, ne) if j == abs(m) - 1 else (fresh + 2 * j + 2, fresh + 2 * j + 3)
        c = [left[0], right[0], right[1], left[1]]
        row.append(c if under == 0 else c[1:] + c[:1])
    rest[x] = row[0]
    return relabel(rest + row[1:])


def split(pd):
    """The two halves of a diagram that is visibly a sum, or None. Not all sums show."""
    n = len(pd)
    where = {}
    for i, x in enumerate(pd):
        for c, e in enumerate(x):
            where.setdefault(e, []).append((i, c))
    face, faces = {}, 0
    for i in range(n):
        for c in range(4):
            if (i, c) in face:
                continue
            at = (i, c)  # the corner between ends c and c + 1
            while at not in face:
                face[at] = faces
                j, d = at
                a, b = where[pd[j][(d + 1) % 4]]
                at = b if a == (j, (d + 1) % 4) else a
            faces += 1
    seen = {}
    for e, ((i, c), _) in where.items():
        sides = frozenset((face[i, c], face[i, (c - 1) % 4]))
        seen.setdefault(sides, []).append(e)
    for cut in seen.values():
        if len(cut) > 1:
            a, b = sorted(cut)[:2]
            # Edges a+1 .. b lie on one side. Close each side up.
            inside = {i for i, x in enumerate(pd) if any(a < e < b for e in x)
                      or (x.count(a) and x.count(b) and b == a + 1)}
            one = [x for i, x in enumerate(pd) if i in inside]
            two = [[a if e == b else e for e in x] for i, x in enumerate(pd) if i not in inside]
            one = [[a if e == b else e for e in x] for x in one]
            one, two = relabel(one) if one else None, relabel(two) if two else None
            if one and two:
                return one, two
    return None


def halves(diagram, rng, tries=3):
    """Split a Regina knot as a sum of two knots, trying a few diagrams of it."""
    d = regina.Link(diagram)
    for _ in range(tries):
        d.simplify()
        if d.size() < 6:
            return None
        parts = split([list(x) for x in d.pdData()])
        if parts:
            small = [as_regina(p) for p in parts]
            for s in small:
                s.simplify()
            # Regina can fail to undo a small unknot diagram, so ask the polynomial too.
            if all(s.size() > 2 and key_of(s) != "1" for s in small):
                return [[list(x) for x in s.pdData()] for s in small]
        inflate(d, 15, rng)
    return None


_names = {}


def name_of(pd):
    """KnotInfo-style name, or None. Mirror images are not told apart."""
    diagram = as_regina(pd)
    key = diagram.sig()  # not HOMFLY, which 5_1 shares with 10_132
    if key not in _names:
        names = []
        for _ in range(3):
            exterior = snappy.Link(pd).exterior()
            try:
                names = [knotinfo_name(m.name()) for m in exterior.identify()]
            except RuntimeError:
                names = []
            names = [n for n in names if n[0].isdigit()]
            names.sort(key=lambda n: n not in unknotting_ranges())  # 11a_140, not SnapPy's 11_499
            if names:
                break
        if not names and exterior.volume() < 0.5:
            names = [torus_name(key_of(diagram))]
        _names[key] = names[0] if names else None
    return _names[key]


_torus = {}


def torus_name(key):
    """The torus knot with this polynomial, for knots that SnapPy finds no hyperbolic structure on."""
    if not _torus:
        for name in ("3_1", "5_1", "7_1", "8_19", "9_1", "10_124"):
            _torus[key_of(as_regina(pd_of(snappy.Link(name))))] = name
    return _torus.get(key)


def seeds():
    """Known chains: (name of the sum, diagram, crossing to change). Published first, then ours."""
    out = [("3_1 # 14a_7385", *TREFOIL)]
    for name, stages in SEQUENCES.items():
        kind, code, changes = stages[0]
        if kind == "dt":
            pd = pd_of(link(kind, code))
            good = _matching(pd, kind, code, changes)
            out += [(name, pd, i) for i in good]
        elif kind == "pd":
            out += [(name, [list(x) for x in code], i) for i in changes]
    for file in ("search_4_1", "search_4_1_wide", "search_5_1"):
        for row in saved_rows(SEARCHES / f"{file}.jsonl"):
            if row["steps"]:
                step = row["steps"][0]
                out.append((f"{row['target']} # {row['partner']}", step["pd"], step["change"]))
    for path in sorted((RESULTS / "certificates").glob("sum_*.json")):
        for sequence in json.loads(path.read_text())["sequences"]:
            first = sequence["changes"][0]
            out.append((" # ".join(k["name"] for k in sequence["summands"]), first["before"], first["change"]))
    for row in saved_rows(SEARCHES / "twist_hits.jsonl"):
        if row["bound"]:
            out.append((row["label"], row["steps"][0]["pd"], row["steps"][0]["change"]))
    return out


def _matching(pd, kind, code, changes):
    """Where the crossings of a DT code sit in the PD code made from it."""
    out = []
    for c in changes:
        want = key_of(as_regina(pd_of(link(kind, [-x if i == c else x for i, x in enumerate(code)]))))
        for i in range(len(pd)):
            if key_of(as_regina(change_crossing(pd, i))) == want:
                out.append(i)
                break
    return out


def diagrams(pd, change, rng, largest=40):
    """Endless (diagram, crossing): other diagrams of the sum that lead to the same M."""
    goal = as_regina(change_crossing(pd, change))
    goal.simplify()
    goal = key_of(goal)
    yield pd, change
    here = as_regina(pd)
    while True:
        new = regina.Link(here)
        if rng.random() < 0.3:
            new.simplify()
        inflate(new, rng.randint(3, 25), rng)
        if new.size() > largest:
            here = as_regina(pd)
            continue
        code = [list(x) for x in new.pdData()]
        good = []
        for i in range(len(code)):
            m = as_regina(change_crossing(code, i))
            m.simplify()
            if m.size() > 3 and key_of(m) == goal:
                good.append(i)
        if good:
            here = new
            yield code, rng.choice(good)


def twist_seed(job):
    """Twist diagrams of one known sum. Returns {key: row}, one row per new (sum, M)."""
    name, pd, change, seconds, seed = job
    rng, stop = random.Random(seed), time.time() + seconds
    random.seed(seed)
    found, sums, count, tried = {}, {}, 0, 0
    for code, i in diagrams(pd, change, rng):
        if time.time() > stop:
            break
        count += 1
        for x in range(len(code)):
            if x == i:
                continue
            for axis in (0, 1):
                m = rng.choice(TWISTS)
                new = twisted(code, x, m, axis)
                if not new:
                    continue
                at = i if m or i < x else i - 1
                tried += 1
                big = as_regina(new)
                big.simplify()
                if not 6 <= big.size() <= 26:
                    continue
                parts = split([list(c) for c in big.pdData()])
                if not parts:
                    continue
                parts = halves(big, rng, 1)
                if not parts:
                    continue
                key = key_of(big)
                if key not in sums:
                    sums[key] = parts
                after = as_regina(change_crossing(new, at))
                after.simplify()
                if after.size() < 3:
                    continue
                pair = key, key_of(after)
                if pair not in found:
                    found[pair] = dict(source=name, sum=sums[key], pd=new, change=at, twist=[m, axis],
                                       before=[code, x, i], after=[list(c) for c in after.pdData()])
    return name, count, tried, found


_measured = {}


def _exact_key(pd):
    return str(as_regina(pd).homflyAZ())


def _excluded(summands, changes):
    """obstructions.excludes, or None where it has no table for a knot or needs too much memory."""
    determinant = 1
    for knot, _ in summands:
        determinant *= abs(_det(next(_colourings(knot.pd))[0]))
    if determinant > MAX_DETERMINANT:
        return None
    try:
        return excludes(summands, changes)
    except (AssertionError, KeyError, ValueError, MemoryError):
        return None


def measured(pd):
    """(Knot, sign) for a PD code: from KnotInfo if we can name it, else from our own bounds.

    The sign is None when HOMFLY does not tell the knot from its mirror image.
    """
    code = tuple(map(tuple, pd))
    if code in _measured:
        return _measured[code]
    name = name_of(pd)
    if name in load(13):
        knot, sign = load(13)[name], None
        if knot.amphichiral:
            sign = 1
        else:
            keys = [_exact_key([list(x) for x in knot.pd]), _exact_key(mirror([list(x) for x in knot.pd]))]
            if keys[0] != keys[1]:
                sign = 1 if _exact_key(pd) == keys[0] else -1
        _measured[code] = knot, sign
        return knot, sign
    tau = pd_to_hfk([tuple(x) for x in pd])["tau"]
    knot = Knot(name=name or f"?{len(pd)}", crossings=len(pd), u_low=1, u_high=99,
                signature=int(signatures(pd, [()])[0]), tau=tau, s=2 * tau, steps=(), torsion=(),
                amphichiral=False, pd=code)
    low = 1
    while low < 3 and _excluded([(knot, 1)], low):
        low += 1
    _measured[code] = Knot(**{**knot.__dict__, "u_low": low}), 1
    return _measured[code]


def judge(row):
    """(a, b, total, reason to skip). A chain of total - 1 changes would prove a failure."""
    a, b = map(measured, row["sum"])
    total = a[0].u_low + b[0].u_low
    signature = sum(int(signatures(p, [()])[0]) for p in row["sum"])
    reason = None
    if total < 3:
        reason = "u sum may be 2"
    elif abs(signature) > 2 * (total - 1):
        reason = "signature"
    elif abs(int(signatures(row["after"], [()])[0])) > 2 * (total - 2):
        reason = "signature of M"
    elif a[1] and b[1] and _excluded([a, b], total - 1):
        reason = "adds"
    return a, b, total, reason


def verify(row):
    """Re-check a hit with SnapPy from its saved diagrams. Returns the bound for u(sum)."""
    pd = row["steps"][0]["pd"]
    changes, new = 0, None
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
        assert new is None or is_unknot(new)
    else:
        assert same_knot(snappy.Link(last["pd"]), snappy.Link(table_diagram(last["name"])))
        assert unknotting_ranges()[last["name"]][1] == last["u"]
    for _ in range(200):
        whole = snappy.Link(pd)
        whole.backtrack(20)
        whole.simplify("global")
        pieces = whole.deconnect_sum()
        if len(pieces) == 2:
            break
    assert len(pieces) == 2, "no visible sum"
    for p in pieces:
        p.simplify("global")
    codes = [pd_of(p) for p in pieces]
    halves_ = row["sum"] if _exact_key(codes[0]) == _exact_key(row["sum"][0]) else row["sum"][::-1]
    for code, half in zip(codes, halves_):
        assert _exact_key(code) == _exact_key(half), "summand polynomial"
        # Torus knots have no hyperbolic structure to compare. Regina's signature of the
        # smallest diagram settles 3_1 and 5_1, which have few diagrams.
        assert as_regina(code).sig() == as_regina(half).sig() or same_knot(snappy.Link(code), snappy.Link(half)), \
            "summand"
    assert changes + last["u"] < row["sum_of_u"]
    return changes + last["u"]


def check_certificate(path):
    """Re-check a file in results/certificates with SnapPy. Returns the number of changes of each sequence."""
    counts = []
    for sequence in json.loads(path.read_text())["sequences"]:
        steps = sequence["changes"]
        for step, following in zip(steps, steps[1:] + [None]):
            new = change_crossing(step["before"], step["change"])
            assert same_knot(snappy.Link(new), snappy.Link(step["after"])) if following else is_unknot(snappy.Link(new))
            assert not following or same_knot(snappy.Link(step["after"]), snappy.Link(following["before"]))
        row = dict(sum=[k["pd"] for k in sequence["summands"]], sum_of_u=99,
                   steps=[dict(pd=steps[0]["before"]), dict(name="0_1", u=0)])
        verify(row)  # the first diagram is the stated sum, chirality included
        for k in sequence["summands"]:
            if k["name"] not in load(13):
                assert name_of(k["pd"]) == k["name"]
                continue
            table = [list(x) for x in load(13)[k["name"]].pd]
            assert _exact_key(k["pd"]) == _exact_key(mirror(table) if k["mirror_of_knotinfo"] else table)
        counts.append(len(steps))
    return counts


def certificate(row):
    """A hit as a sequence in the format of results/certificates, with every change explicit."""
    changes = [dict(before=s["pd"], change=s["change"], after=s["after"]) for s in row["steps"] if "after" in s]
    last = row["steps"][-1]
    if last["name"] != "0_1":  # replace the tabulated u = 1 by a change in KnotInfo's diagram
        table = [list(x) for x in load(13)[last["name"]].pd]
        for pd in (table, mirror(table)):
            i = one_change_from_unknot(pd)
            if _exact_key(pd) == _exact_key(last["pd"]) and i is not None:
                changes.append(dict(before=pd, change=i, after=change_crossing(pd, i)))
                break
        else:
            raise ValueError("no single change found in the table diagram")
    summands = []
    for half in row["sum"]:
        knot, sign = measured(half)
        summands.append(dict(name=knot.name, mirror_of_knotinfo=sign == -1, pd=half,
                             signature=int(signatures(half, [()])[0])))
    code, x, first = row["before"]
    return dict(found_from=row["source"], twist=row["twist"], seed=row["seed"], summands=summands, changes=changes,
                diagram_before_twist=dict(pd=code, twisted_crossing=x, first_change=first))


def limit_memory(gigabytes=3.4):
    """Make a worker fail with MemoryError instead of taking the machine down."""
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (int(gigabytes * 2**30),) * 2)


def label_of(a, b):
    """The same text for a sum and its mirror image. m marks the mirror of KnotInfo's knot, ? means unsure."""
    def text(flip):
        parts = []
        for knot, sign in (a, b):
            sign = sign if sign is None or knot.amphichiral else sign * flip
            parts.append(knot.name + ("" if sign == 1 else "?" if sign is None else "m"))
        return " # ".join(sorted(parts))
    return min(text(1), text(-1), key=lambda t: (t.count("m"), t))


def _flipped(label):
    """label_of() for text in the older logs, which did not treat mirror images as equal."""
    def turn(part):
        name = part.rstrip("m")
        if part.endswith("?") or (name in load(13) and load(13)[name].amphichiral):
            return part
        return name if part.endswith("m") else name + "m"
    parts = label.split(" # ")
    return min(" # ".join(sorted(parts)), " # ".join(sorted(map(turn, parts))), key=lambda t: (t.count("m"), t))


_failing, _tried = set(), set()


def load_history():
    """Sums known to fail, and the (sum, M) that the search tried since its fixes of 2026-12-25."""
    with open(RESULTS / "pairs.csv") as f:
        for p in csv.DictReader(f):
            if p["status"] == "fails":
                _failing.add(_flipped(f"{p['knot1']} # {p['knot2']}{'m' if p['mirror2'] == 'yes' else ''}"))
    for row in saved_rows(SEARCHES / "twist_hits.jsonl"):
        if row["bound"]:
            _failing.add(label_of(*map(measured, row["sum"])))
    for row in saved_rows(SEARCHES / "twist.jsonl"):
        if row["seed"] >= FIXED:
            for label, sig, _ in row["tests"]:
                _tried.add((_flipped(label), key_of(regina.Link.fromSig(sig))))


def work(job):
    """Twist one seed, then try to undo each new M. Returns (summary, hits)."""
    seed_row, twist_seconds, seconds, seed, per_sum, avoid, want = job
    name, count, tried, found = twist_seed((*seed_row, twist_seconds, seed))
    rng = random.Random(seed)
    reasons, tests, hits, used = {}, [], [], {}
    rows = list(found.values())
    rng.shuffle(rows)
    wanted = {key_of(as_regina(table_diagram(n))) for n in want}
    for row in sorted(rows, key=lambda r: len(r["after"])):
        if wanted and not wanted & {key_of(as_regina(p)) for p in row["sum"]}:
            reasons["not a wanted knot"] = reasons.get("not a wanted knot", 0) + 1
            continue
        a, b, total, reason = judge(row)
        label = label_of(a, b)
        if not reason and total > 4:
            reason = "u sum above 4"
        if not reason and {a[0].name, b[0].name} & set(avoid):
            reason = "avoided knot"
        if not reason and label in _failing:
            reason = "known failure"
        if not reason and "?" not in label and (label, key_of(as_regina(row["after"]))) in _tried:
            reason = "M tried before"
        if not reason and used.get(label, 0) >= per_sum:
            reason = "enough M for this sum"
        if reason:
            reasons[reason] = reasons.get(reason, 0) + 1
            continue
        used[label] = used.get(label, 0) + 1
        pieces = snappy.Link(row["after"]).deconnect_sum()
        if len(pieces) > 1:
            steps = undo_pieces(pieces) if len(pieces) <= total - 2 else None
        else:
            steps = undo(row["after"], total - 2, seconds, rng)
        tests.append([label, as_regina(row["after"]).sig(), bool(steps)])
        if steps:
            _failing.add(label)  # one is enough for this round
            row |= dict(label=label, seed=seed, sum_of_u=total,
                        steps=[dict(pd=row["pd"], change=row["change"], after=row["after"])] + steps)
            try:
                row["bound"] = verify(row)
            except AssertionError as e:
                row["bound"], row["problem"] = None, repr(e)
            hits.append(row)
    return dict(source=name, seed=seed, diagrams=count, twists=tried, sums=len({k[0] for k in found}),
                skipped=reasons, tests=tests), hits


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--check", type=Path, help="re-check a certificate and stop")
    ap.add_argument("--rounds", type=int, default=30, help="one known chain each, in turn")
    ap.add_argument("--first", type=int, default=0, help="number of the first round, used as random seed")
    ap.add_argument("--twisting", type=float, default=20, help="seconds of twisting per round")
    ap.add_argument("--seconds", type=float, default=3, help="to undo each M")
    ap.add_argument("--per-sum", type=int, default=6, help="M tried for each sum in a round")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--avoid", nargs="*", default=[], help="skip sums with these knots")
    ap.add_argument("--want", nargs="*", default=[], help="only sums with one of these knots")
    ap.add_argument("--out", default="twist", help="name of the results files")
    ap.add_argument("--only", nargs="*", help="only chains of these sums, such as '4_1 # 9_10'")
    args = ap.parse_args()
    if args.check:
        print("crossing changes in each sequence:", check_certificate(args.check))
        raise SystemExit
    by_name = {}
    for s in seeds():
        name = " # ".join(sorted(part.rstrip("m") for part in s[0].split(" # ")))
        if not args.only or name in args.only:
            by_name.setdefault(name, []).append(s)
    names = list(by_name)
    pick = lambda r: by_name[names[r % len(names)]][r // len(names) % len(by_name[names[r % len(names)]])]
    jobs = [(pick(r), args.twisting, args.seconds, r, args.per_sum, args.avoid, args.want)
            for r in range(args.first, args.first + args.rounds)]
    load_u_one()  # before forking, so that every worker has it
    with open(SEARCHES / f"{args.out}.jsonl", "a", newline="\n") as log, \
            open(SEARCHES / f"{args.out}_hits.jsonl", "a", newline="\n") as out:
        # A new pool now and then hands back memory held in caches.
        for start in range(0, len(jobs), 4 * args.jobs):
            load_history()  # workers inherit it
            with Pool(args.jobs, limit_memory) as pool:
                for summary, hits in pool.imap_unordered(work, jobs[start:start + 4 * args.jobs]):
                    log.write(json.dumps(summary) + "\n")
                    log.flush()
                    for h in hits:
                        out.write(json.dumps(h) + "\n")
                        out.flush()
                    print(summary["seed"], summary["source"], len(summary["tests"]), "tested",
                          sorted({h["label"] + ("" if h["bound"] else " UNVERIFIED") for h in hits}), flush=True)
