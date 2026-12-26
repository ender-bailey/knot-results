"""Write the finite checks for the rule about slopes.

Run from the repository root:
    python lean/tools/slope.py

For the outsides of the tangle in P and Q, this prints the vectors, conditions and paths that `Temp.steep` in
`lean/KnotCert/Rule.lean` asks for. For a tangle it prints its slope and the numbering that shows it, for
`slope_of_check`. Lean checks all of it, so nothing here has to be trusted.
"""
from fractions import Fraction
from math import lcm

from certify import lean
from lower_bound import conditions, orthogonal

# The two templates, as Lean prints `gap [..]`: crossings, ends (l, h, r, t), which corners are white, and how many
# crossings of a row have to be there before the signature reaches 4.
OUTSIDES = {
    "P": ([(3, 4, 2, 1), (5, 6, 4, 3), (8, 5, 1, 7), (9, 10, 6, 8), (11, 12, 10, 9), (13, 14, 12, 11), (15, 16, 14, 13),
           (18, 15, 7, 17), (19, 20, 16, 18), (22, 19, 17, 21)], (22, 20, 21, 2), "0000000000", 1),
    "Q": ([(3, 4, 2, 1), (5, 6, 4, 3), (6, 7, 8, 2), (9, 10, 7, 5), (11, 12, 10, 9), (12, 13, 14, 8), (15, 16, 13, 11),
           (17, 18, 16, 15), (18, 19, 20, 14), (21, 22, 19, 17), (23, 24, 22, 21)], (24, 20, 23, 1), "11111111111", 0),
}


def painted(white):
    return [(w == "1", True, True) for w in white]


def way(pd, white, x, y):
    """Edges from `x` to `y`, each next to the one before at a white corner."""
    near = {}
    for (a, b, c, d), w in zip(pd, white):
        for p, q in ((a, b), (c, d)) if w == "1" else ((b, c), (d, a)):
            near.setdefault(p, []).append(q)
            near.setdefault(q, []).append(p)
    back, queue = {x: None}, [x]
    for z in queue:
        for w in near.get(z, []):
            if w not in back:
                back[w] = z
                queue.append(w)
    found = [y]
    while found[-1] != x:
        found.append(back[found[-1]])
    return found[::-1]


def outside(name):
    pd, (l, h, r, t), white, bars = OUTSIDES[name]
    more = pd + [(l, r, t, h)] * bars
    vectors = orthogonal(more, painted(white + "1" * bars), 1)
    pairs, paths = conditions(pd, painted(white), 1)
    return vectors, pairs, paths, way(pd, white, l, r), way(pd, white, h, t)


def shading(X):
    """Which first corners are white, if the regions above and below are."""
    places = {}
    for i, c in enumerate(X):
        for k, x in enumerate(c):
            places.setdefault(x, []).append((i, k))
    white, todo = {}, [(places[x][0], w) for x, w in enumerate((True, False, False, True))]
    for (i, k), w in todo:
        if i in white:
            assert white[i] == (w == (k % 2 == 0))
            continue
        white[i] = w == (k % 2 == 0)
        for j in range(4):
            here = white[i] == (j % 2 == 0)
            todo += [(q, not here) for q in places[X[i][j]] if q != (i, j)]
    return "".join("01"[white[i]] for i in range(len(X)))


def slope(X):
    """The slope, the shading, and a numbering of the edges times a common denominator."""
    white = shading(X)
    size = max(max(c) for c in X) + 1
    parent = list(range(size))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for (a, b, c, d), w in zip(X, white):
        for p, q in ((a, b), (c, d)) if w == "1" else ((b, c), (d, a)):
            parent[find(p)] = find(q)
    assert find(0) == find(2) and find(1) == find(3) and find(0) != find(1)
    inner = sorted({find(x) for x in range(size)} - {find(0), find(1)})
    rows = []
    for g in inner:
        row = {}
        for (a, _, c, _), w in zip(X, white):
            s = 1 if w == "1" else -1
            for p, q in ((a, c), (c, a)):
                if find(p) == g:
                    row[g] = row.get(g, 0) + s
                    row[find(q)] = row.get(find(q), 0) - s
        rows.append([Fraction(row.get(x, 0)) for x in inner] + [Fraction(-row.get(find(0), 0))])
    n = len(inner)
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
    value = {find(0): Fraction(1), find(1): Fraction(0), **{g: rows[i][-1] for i, g in enumerate(inner)}}
    z = [value[find(x)] for x in range(size)]
    total = sum((1 if w == "1" else -1) * (z[a] - z[c]) ** 2 for (a, _, c, _), w in zip(X, white))
    scale = lcm(*(x.denominator for x in z))
    return -total, white, scale, [int(x * scale) for x in z]


def differences(X, white, v):
    """Differences between edges with the same number that add up to the form with `v` in one place."""
    near, left = {}, {}
    for (a, b, c, d), w in zip(X, white):
        for p, q in ((a, b), (c, d)) if w == "1" else ((b, c), (d, a)):
            near.setdefault(p, []).append((q, (p, q)))
            near.setdefault(q, []).append((p, (p, q)))
        s = (1 if w == "1" else -1) * (v[a] - v[c])
        left[a] = left.get(a, 0) + s
        left[c] = left.get(c, 0) - s
    near[0].append((1, (0, 1)))
    near[1].append((0, (0, 1)))
    found, seen = [], set()
    for root in sorted(near):
        if root in seen:
            continue
        order = [(root, None, None)]
        seen.add(root)
        for x, _, _ in order:
            for y, pair in near[x]:
                if y not in seen:
                    seen.add(y)
                    order.append((y, x, pair))
        for x, before, pair in reversed(order[1:]):
            c = left.get(x, 0)
            if c:
                found.append((c if pair[0] == x else -c, *pair))
                left[before] = left.get(before, 0) + c
        assert left.get(root, 0) == 0
    return found


TANGLES = {
    "cross": [(4, 5, 6, 1), (5, 7, 3, 6), (8, 9, 4, 0), (10, 11, 9, 8), (2, 7, 11, 10)],
    "cross'": [(4, 5, 6, 1), (5, 7, 8, 6), (7, 9, 3, 8), (10, 11, 4, 0), (12, 13, 11, 10), (14, 15, 13, 12), (2, 9, 15, 14)],
}

if __name__ == "__main__":
    for name in OUTSIDES:
        print(name, *map(lean, outside(name)), sep="\n  ")
    for name, X in TANGLES.items():
        N, white, scale, v = slope(X)
        print(f"{name}: slope {N}, numbers times {scale}")
        print(*map(lean, (painted(white), v, differences(X, white, v), way(X, white, 0, 2), way(X, white, 1, 3))),
              sep="\n  ")
