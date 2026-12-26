"""Write lean/KnotCert/StepTable.lean: the step law for each stage of the certificates of infinite families.

    python lean/tools/steps.py            (from the root of the repository, writes the file)
    python lean/tools/steps.py --print    (only prints the numbers)

Each stage of results/certificates/family_*.json has a crossing that stands for a row and a crossing to change. The script colours the
diagram so that the regions below and above the row are white, numbers the white regions, and works out the determinants a m + b
and a' m + b' and the square root t in |a b' - a' b| = 2 t^2. Lean checks all of it again.
"""
import json
import random
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FAMILIES = [  # name, certificate, what it is
    ("R", "family_3_1_10_6", "3_1 with R_n (published)"),
    ("K", "family_4_1_9_10", "4_1 with K_n (published)"),
    ("L", "family_4_1_13a1475", "4_1 with L_n"),
    ("T", "family_4_1_13a1295", "4_1 with T_n"),
    ("P", "family_5_1_8_2", "5_1 with P_n"),
    ("Q", "family_5_1_9_20_one_route", "5_1 with Q_n"),
    ("V", "family_6_2_13a2697", "6_2 with V_n"),
    ("U", "family_6_2_13a4293", "6_2 with U_n"),
    ("Y", "family_6_2_11a144", "6_2 with Y_n"),
    ("Z", "family_7_6_13a2697", "7_6 with V_n"),
    ("W", "family_7_7_9_13", "7_7 with W_n"),
    ("M", "family_8_13_9_13", "8_13 with W_n"),
    ("N", "family_8_13_14a10140", "8_13 with Z_n"),
    ("O", "family_7_7_14a10140", "7_7 with Z_n"),
    ("S", "family_3_1_12a763", "3_1 with S_n"),
]


def faces(pd):
    """The face at each corner (i, p), which lies between the ends p and p + 1 of crossing i."""
    parent = {(i, p): (i, p) for i in range(len(pd)) for p in range(4)}

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    ends = {}
    for i, c in enumerate(pd):
        for p, e in enumerate(c):
            ends.setdefault(e, []).append((i, p))
    for (i, p), (j, q) in ends.values():
        parent[find((i, p))] = find((j, (q - 1) % 4))
        parent[find((i, (p - 1) % 4))] = find((j, q))
    return {x: find(x) for x in parent}


def colours(pd, face, start):
    """Chessboard colouring, True for the colour of the corner `start`."""
    white, todo = {face[start]: True}, [face[start]]
    corners = {}
    for x, f in face.items():
        corners.setdefault(f, []).append(x)
    while todo:
        f = todo.pop()
        for i, p in corners[f]:
            for q in range(4):
                g, value = face[i, q], white[f] == ((p + q) % 2 == 0)
                if g not in white:
                    white[g] = value
                    todo.append(g)
                assert white[g] == value
    return white


def det(m):
    m, value = [[Fraction(x) for x in r] for r in m], Fraction(1)
    for k in range(len(m)):
        p = next((r for r in range(k, len(m)) if m[r][k]), None)
        if p is None:
            return 0
        if p != k:
            m[k], m[p], value = m[p], m[k], -value
        value *= m[k][k]
        for r in range(k + 1, len(m)):
            c = m[r][k] / m[k][k]
            m[r] = [x - c * y for x, y in zip(m[r], m[k])]
    return int(value)


def steady(m):
    """Can `chio` compute this determinant, without a zero on the diagonal?"""
    return all(det([r[:k] for r in m[:k]]) for k in range(1, len(m)))


def stage(entry, rng):
    pd, x, axis, at = entry["pd"], entry["twist"], entry["axis"], entry.get("change", 0)
    face = faces(pd)
    white = colours(pd, face, (x, axis))
    sw, se, ne, nw = pd[x][axis:] + pd[x][:axis]
    keep = [i for i in range(len(pd)) if i != x]
    rest, at = [pd[i] for i in keep], keep.index(at)
    whites = [white[face[i, 0]] for i in keep]
    beside, joins = {}, {}
    for i, w in zip(keep, whites):
        for p in ((0, 2) if w else (1, 3)):
            a, b = pd[i][p], pd[i][(p + 1) % 4]
            beside[a] = beside[b] = face[i, p]
            joins.setdefault(a, set()).add(b)
            joins.setdefault(b, set()).add(a)
    names = sorted({f for f, w in white.items() if w})
    assert set(beside.values()) == set(names) and beside[sw] == beside[se] and beside[nw] == beside[ne]

    def matrix(changed, row, number):
        m = [[0] * len(names) for _ in names]
        for k, (c, w) in enumerate(zip(rest, whites)):
            s = (1 if w else -1) * (-1 if changed and k == at else 1)
            i, j = (number[beside[c[p]]] for p in ((0, 2) if w else (0, 2)))
            for a, b, v in ((i, i, s), (j, j, s), (i, j, -s), (j, i, -s)):
                m[a][b] += v
        i, j = number[beside[sw]], number[beside[nw]]
        for a, b, v in ((i, i, row), (j, j, row), (i, j, -row), (j, i, -row)):
            m[a][b] += v
        return [r[1:] for r in m[1:]]

    while True:  # an order of the regions that never gives a zero pivot
        order = names[:]
        rng.shuffle(order)
        number = {f: k for k, f in enumerate(order)}
        ms = {(c, r): matrix(c, r, number) for c in (False, True) for r in (0, 1)}
        if all(map(steady, ms.values())):
            break
    d = {k: det(m) for k, m in ms.items()}
    before, after = ((d[c, 1] - d[c, 0], d[c, 0]) for c in (False, True))

    def walk(e, seen):
        seen.add(e)
        out = [e]
        for g in sorted(joins[e]):
            if g not in seen:
                out += walk(g, seen) + [e]
        return out

    paths = [walk(min(e for e in beside if beside[e] == f), set()) for f in order]
    square = abs(before[0] * after[1] - after[0] * before[1])
    t = isqrt(square // 2)
    assert 2 * t * t == square
    regions = [number[beside[e]] if e in beside else 0 for e in range(max(beside) + 1)]
    return dict(rest=rest, at=at, ends=(sw, nw, se, ne), whites=whites, regions=regions, top=len(names) - 1, paths=paths,
                before=before, after=after, root=t, axis=axis)


def lean(value):
    if isinstance(value, bool):
        return str(value).lower()
    if isinstance(value, (list, tuple)):
        left, right = "[]" if isinstance(value, list) else "()"
        return left + ", ".join(map(lean, value)) + right
    return str(value)


def main():
    out, rows = [], []
    for name, file, what in FAMILIES:
        stages = json.loads((ROOT / "results/certificates" / f"{file}.json").read_text())["stages"]
        found = [stage(s, random.Random(1)) for s in stages]
        rows.append((name, what, found))
        print(name, " ".join(f"{s['before']}->{s['after']} t={s['root']} axis={s['axis']} regions={s['top'] + 1}" for s in found))
        parts = []
        for s in found:
            rest = [tuple(c) for c in s["rest"]]
            parts.append(f"⟨{lean(rest)},\n    {s['at']}, {lean(s['ends'])}, {lean(s['whites'])},\n    {lean(s['regions'])}, {s['top']},\n"
                         f"    {lean(s['paths'])},\n    {lean(s['before'])}, {lean(s['after'])}, {s['root']}⟩")
        out.append(f"/-- {what}: the three changes of `results/certificates/{file}.json`. -/\ndef {name}_stages : List Stage := [\n  "
                   + ",\n  ".join(parts) + "]\n\n" +
                   f"theorem {name}_route : Stage.route {name}_stages = true := by decide +kernel\n" +
                   f"theorem {name}_law : ∀ S ∈ {name}_stages, S.Holds := Stage.route_holds {name}_route\n" +
                   f"theorem {name}_roots : {name}_stages.map (·.root) = {lean([s['root'] for s in found])} := rfl\n")
    if "--print" in sys.argv:
        return
    head = '''import KnotCert.Stage

/-!
# The step law in the known infinite families

Written by `lean/tools/steps.py`. One list of three stages for each family, with the diagrams of `results/certificates`. `X_law`: for every
number of crossings in the free spot, the determinants before and after each change are the lines given here, and the law holds
with the whole numbers `X_roots`. `X_route`: after a change the numbers are those of the next stage, and at the end the determinant is
1 or -1 for every row. That two stages show the same knots is not proved here.
-/

namespace KnotCert

'''
    (ROOT / "lean/KnotCert/StepTable.lean").write_text(head + "\n".join(out) + "\n#print axioms spot_law\n#print axioms Squared.last\n#print axioms no_last_step\n#print axioms Squared.before_last\n" +
        "#print axioms clasp_step\n" + "".join(f"#print axioms {name}_law\n" for name, _, _ in FAMILIES) + "\nend KnotCert\n")


if __name__ == "__main__":
    main()
