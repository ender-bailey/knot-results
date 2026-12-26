"""Write lean/KnotCert/Needs3.lean: the finite check behind "these partners need three changes, if OwensDonaldson holds".

    python lean/tools/crowd.py

`Temp.crowded` in Crowd.lean says what has to hold for a template whose gap takes a row of crossings. For each family this
finds the colouring in which the Goeritz form of the whole knot is definite, the white regions outside the row, and the
conditions that bound the rank. Lean checks everything, so nothing here has to be trusted.
"""
import re
from itertools import product as product_of

from certify import ROOT, layout, lean
from lower_bound import face_vectors, form, painted

# name -> (template, free label, type of the crossings in the row, does the check use a row of 3 crossings and not of 2?)
FAMILIES = {"R": ("TangleT", 27, False, False), "RO": ("TangleT", 27, False, True), "K": ("TangleF", 25, False, False),
            "L": ("TangleL", 25, True, False)}


def template(module):
    text = (ROOT / f"lean/KnotCert/{module}.lean").read_text()
    crossings, *ends = re.search(r"def outside : Temp := ⟨\[(.*?)\], (\d+), (\d+), (\d+), (\d+)⟩", text).groups()
    return [tuple(map(int, c.split(","))) for c in re.findall(r"\(([^)]*)\)", crossings)], tuple(map(int, ends))


def col(u, sw, se, ne, nw):
    return (sw, se, ne, nw) if u else (se, ne, nw, sw)


def conditions(pd, bits, l, r):
    """Pairs of edges, and for each crossing a path through white corners and these pairs that makes its square vanish.

    (l, r) counts as a pair from the start.
    """
    near = {x: [] for c in pd for x in c} | {l: [], r: []}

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

    join(l, r)
    for (a, b, c, d), (white, _, _) in zip(pd, bits):
        for x, y in ((a, b), (c, d)) if white else ((b, c), (d, a)):
            join(x, y)
    pairs = []
    for a, _, c, _ in pd:
        if not path(a, c):
            pairs.append((a, c))
            join(a, c)
    return pairs, [path(a, c) for a, _, c, _ in pd]


def evidence(name):
    module, M, u, three = FAMILIES[name]
    rest, (l, h, r, t) = template(module)
    row = [(l, h), (M, M + 1), (M + 2, M + 3), (r, t)] if three else [(l, h), (M, M + 1), (r, t)]
    pd = rest + [col(u, x, x2, y2, y) for (x, y), (x2, y2) in zip(row, row[1:])]
    bits, walk, faces = layout(pd)
    if bits[-1][0] == u:
        bits = painted(bits, True)
    k, e = len(rest), -1 if u else 1
    assert all(w == (not u) and (o == p) == u for w, o, p in bits[k:]) and all((1 if w else -1) == e for w, _, _ in bits)
    regions = [v for v in face_vectors(pd, bits) if not v[l] and not any(v[x] for x, _ in row[1:-1])]
    regions = [v[:M] for v in regions]
    last = next(v for v in regions if v[r])  # the only one that meets the row
    product = lambda v, w: e * form(rest, bits, v, w)
    shorter = True
    while shorter:  # a shorter vector means that the check covers shorter rows
        shorter = False
        for i, j, sign in product_of(range(len(regions)), range(len(regions)), (1, -1)):
            new = [x + sign * y for x, y in zip(regions[i], regions[j])]
            if i != j and last not in (regions[i], regions[j]) and product(new, new) < product(regions[i], regions[i]):
                regions[i], shorter = new, True
    regions.sort(key=lambda v: (v is not last, product(v, v)))
    first = [v for v in regions if v is not last and product(v, v) == 2]
    rows = first + [0, 1] + [v for v in regions if v not in first]
    p, a = rows.index(last), rows.index(0)
    bound = max([5, product(last, last) + 2] + [product(v, v) for v in regions if v is not last])

    def entry(x, y):
        if isinstance(x, list) and isinstance(y, list):
            return product(x, y)
        return 2 * int(x == y) if isinstance(x, int) and isinstance(y, int) else 0

    table = [[entry(x, y) for y in rows[i:]] for i, x in enumerate(rows)]
    pairs, paths = conditions(rest, bits, l, r)
    assert len(pairs) == len(regions) - 1
    print(name, "squares:", [product(last, last) + 1] + [product(v, v) for v in regions[1:]], "- for rows longer than", bound)
    return dict(module=module, M=M, u=u, three=three, layout=(bits, walk, faces), rows=rows, p=p, a=a, pairs=pairs, paths=paths,
                bound=bound, table=table)


def main():
    text = """import KnotCert.Crowd
import KnotCert.TangleT
import KnotCert.TangleF
import KnotCert.TangleL

/-! # Evidence for `Temp.needs_three`. Written by lean/tools/crowd.py -/

namespace KnotCert.Needs3

"""
    for name in FAMILIES:
        E = evidence(name)
        rows = ", ".join(f".extra {x}" if isinstance(x, int) else f".region {lean(x)}" for x in E["rows"])
        text += f"def layout{name} : Layout := ⟨{', '.join(lean(x) for x in E['layout'])}⟩\n\n"
        text += f"def rows{name} : List OuterRow := [{rows}]\n\n"
        text += (f"theorem crowded{name} : {E['module']}.outside.crowded {lean(E['u'])} {lean(E['three'])} {E['M']} layout{name} rows{name} {E['p']} {E['a']} "
                 f"{E['a'] + 1}\n    {lean(E['pairs'])}\n    {lean(E['paths'])}\n    {E['bound']}\n    {lean(E['table'])} = true := by decide +kernel\n\n")
    (ROOT / "lean/KnotCert/Needs3.lean").write_text(text + "end KnotCert.Needs3\n")


if __name__ == "__main__":
    main()
