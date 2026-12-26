"""Write Lean lower bounds for unknotting numbers, from the signature.

Run from the repository root:
    python lean/tools/lower_bound.py 3_1 5_1 7_1 8_2 8_19 9_1 9_6 9_20 10_2 10_46 10_124 10_134 12a_763 4_1 7_7 8_13 9_13 10_41 11a_140 11a_174 12a_378 12a_528 12a_541 13a_2116 14a_10540

For each knot's KnotInfo diagram and its mirror image, this finds a colouring,
orthogonal vectors on which the Goeritz form has the sign of the signature, and
conditions that make every square of the other sign vanish. Lean checks them, so
nothing here has to be trusted. The bound can be too low if the diagram is not
alternating, and the script prints every bound it writes. If the signature gives
nothing, a colouring mod a small prime shows that at least one change is needed.
"""
import json
import sys
from fractions import Fraction
from itertools import combinations
from math import lcm

from certify import ROOT, layout, lean, lean_pd, mirror
from knotknower.knotinfo import load


def painted(bits, flip):
    """(white, ac, bd) as in Lean's paint, with the colours swapped if flip."""
    return [(w != flip, o, p) for w, o, p in bits]


def correction(bits):
    return sum(0 if (o == p) == w else (1 if w else -1) for w, o, p in bits)


def face_vectors(pd, bits):
    """One vector for each white face: 1 on the edges around it."""
    parent = {x: x for c in pd for x in c}

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for (a, b, c, d), (white, _, _) in zip(pd, bits):
        for x, y in ((a, b), (c, d)) if white else ((b, c), (d, a)):
            parent[find(x)] = find(y)
    return [[int(find(n) == root) if n in parent else 0 for n in range(max(parent) + 1)]
            for root in sorted({find(x) for x in parent})]


def form(pd, bits, v, w):
    return sum((1 if white else -1) * (v[a] - v[c]) * (w[a] - w[c])
               for (a, _, c, _), (white, _, _) in zip(pd, bits))


def orthogonal(pd, bits, e):
    """Orthogonal integer vectors on which the form has sign e, as many as exist."""
    def f(v, w):
        return form(pd, bits, v, w)

    left, chosen = [[Fraction(x) for x in v] for v in face_vectors(pd, bits)], []
    while left:
        v = next((v for v in left if f(v, v)), None) or next(
            ([x + y for x, y in zip(v, w)] for v, w in combinations(left, 2) if f(v, w)), None)
        if v is None:
            break
        if e * f(v, v) > 0:
            scale = lcm(*(x.denominator for x in v))
            chosen.append([int(x * scale) for x in v])
        left = [[x - f(v, w) / f(v, v) * y for x, y in zip(w, v)] for w in left]
        left = [w for w in left if any(w)]
    return chosen


def conditions(pd, bits, e):
    """Pairs of edges, and for each square of sign -e a path that makes it vanish."""
    near = {x: [] for c in pd for x in c}

    def join(x, y):
        near[x].append(y)
        near[y].append(x)

    def path(x, y):
        back, queue = {x: None}, [x]
        for z in queue:
            for w in near[z]:
                if w not in back:
                    back[w] = z
                    queue.append(w)
        if y not in back:
            return None
        found = [y]
        while found[-1] != x:
            found.append(back[found[-1]])
        return found[::-1]

    for (a, b, c, d), (white, _, _) in zip(pd, bits):
        for x, y in ((a, b), (c, d)) if white else ((b, c), (d, a)):
            join(x, y)
    pairs, other = [], [c for c, (w, _, _) in zip(pd, bits) if (1 if w else -1) != e]
    for a, _, c, _ in other:
        if not path(a, c):
            pairs.append((a, c))
            join(a, c)
    return pairs, [path(a, c) for a, _, c, _ in other]


def evidence(pd):
    """The best lower bound found, and what Lean needs to check it."""
    bits, walk, faces = layout(pd)
    found = []
    for flip in (False, True):
        for e in (1, -1):
            new = painted(bits, flip)
            vectors, (pairs, paths) = orthogonal(pd, new, e), conditions(pd, new, e)
            size = len(vectors) - len(pairs) - e * correction(new)
            found.append(((size + 1) // 2, (new, walk, faces), e, vectors, pairs, paths))
    return max(found, key=lambda f: (f[0], -len(f[4])))


def colouring(pd, p):
    """Values mod p on the edges that follow Fox's rule and are not constant, or None."""
    size = max(max(c) for c in pd) + 1
    rows = []
    for a, b, c, d in pd:
        for terms in (((b, 1), (d, -1)), ((a, 1), (c, 1), (b, -2))):
            row = [0] * size
            for x, t in terms:
                row[x] = (row[x] + t) % p
            rows.append(row)
    pivots = {}
    for row in rows:
        for x, pivot in pivots.items():
            row = [(r - row[x] * q) % p for r, q in zip(row, pivot)]
        lead = next((x for x in range(size) if row[x]), None)
        if lead is None:
            continue
        inverse = pow(row[lead], -1, p)
        row = [r * inverse % p for r in row]
        pivots = {x: [(q - q0 * r) % p for q, r in zip(pivot, row)]
                  for x, pivot in pivots.items() for q0 in (pivot[lead],)}
        pivots[lead] = row
    used = {x for c in pd for x in c}
    for free in used - set(pivots):
        values = [0] * size
        values[free] = 1
        for x, pivot in pivots.items():
            values[x] = -pivot[free] % p
        if len({values[x] for x in used}) > 1:
            return values
    return None


def by_colouring(name, pd, shown):
    p, values = next((p, v) for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
                     if (v := colouring(pd, p)))
    print(f"{name}: 1, by a colouring mod {p}")
    return f"""theorem {name} {{n : Nat}} (h : Unknots {shown} n) : 1 \u2264 n :=
  needs_of_tinted {p} (v := {lean(values)}) (by decide +kernel) h
"""


def theorem(name, pd, shown):
    m, parts, e, vectors, pairs, paths = evidence(pd)
    if m < 1:
        return by_colouring(name, pd, shown)
    print(f"{name}: {m}")
    shape = "\u27e8" + ", ".join(map(lean, parts)) + "\u27e9"
    return f"""theorem {name} {{n : Nat}} (h : Unknots {shown} n) : {m} \u2264 n :=
  needs_of_bounds (L := {shape})
    (e := {e}) (vs := {lean(vectors)})
    (ks := {lean(pairs)}) (paths := {lean(paths)})
    (by decide) (by decide +kernel) h
"""


def diagram(name):
    """KnotInfo's diagram, or for a knot that is not in its table the one in our certificate."""
    if name in (knots := load(13)):
        return [list(c) for c in knots[name].pd]
    for path in sorted((ROOT / "results" / "certificates").glob("lean_*.json")):
        own = json.loads(path.read_text()).get("own", {})
        if name in own:
            return own[name]
    raise SystemExit(f"no diagram for {name}")


def write(names):
    text = """import KnotCert.Tints

/-! Lower bounds from the signature or a colouring, for KnotInfo's diagrams and their mirror images.

Generated by `lean/tools/lower_bound.py`. Do not edit. -/

namespace KnotCert.Lower

"""
    for n in names:
        pd = diagram(n)
        text += f"def k{n} : Diagram := {lean_pd(pd)}\n\n"
        text += theorem(f"needs_{n}", pd, f"k{n}") + "\n"
        text += theorem(f"needs_mirror_{n}", mirror(pd), f"(mirror k{n})") + "\n"
    path = ROOT / "lean" / "KnotCert" / "Lower.lean"
    path.write_text(text + "end KnotCert.Lower\n")


if __name__ == "__main__":
    write(sys.argv[1:])
