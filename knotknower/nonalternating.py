"""Correction terms of the double branched cover for the 53 non-alternating knots
with up to 10 crossings.

- Montesinos knots: the cover, or its mirror, bounds a positive definite
  star-shaped plumbing. That has at most one bad vertex, so its form gives the
  correction terms exactly (Ozsvath-Szabo, arXiv:math/0203265).
- The other 20: J. Greene's table, arXiv:0805.1381, Section 7.2, copied to
  greene_table.json. Entry i in row-major order over the moduli is d(i) times the
  denominator. "reduced" is -2 times the Euler characteristic of the reduced
  Floer homology, for the four covers that are not L-spaces.

Names in tables do not fix the mirror image, and the table has two misprints (see
"note"). So `table` checks every knot against KnotInfo's diagram:

1. Modulo 2, the values must agree with a Goeritz matrix.
2. Their sum must agree with the Casson-Walker invariant, which the Jones
   polynomial gives (Mullins; Rustamov). This skips 10_139 and 10_145, whose
   reduced homology we do not compute. Step 1 already fixes their orientation.
"""
import json
import re
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import ceil, floor
from pathlib import Path

import numpy as np
from database_knotinfo import link_list

NOT_L_SPACES = {"10_139", "10_145"}  # their sums differ from the Casson-Walker value
GREENE = Path(__file__).resolve().parent / "greene_table.json"


@lru_cache(None)
def _montesinos():
    return {r["name"]: r["montesinos_notation"] for r in link_list()}


def plumbing(fractions):
    """Positive definite plumbing matrix for the Seifert space with these invariants, up to mirror."""
    if sum(fractions) > 0:
        fractions = [-f for f in fractions]
    rows = [[-sum(floor(f) for f in fractions)]]
    for f in fractions:
        rest, previous = 1 / (f - floor(f)), 0
        while True:
            a = ceil(rest)
            for row in rows:
                row.append(0)
            rows.append([0] * len(rows) + [a])
            rows[previous][-1] = rows[-1][previous] = -1
            previous = len(rows) - 1
            if a == rest:
                break
            rest = 1 / (a - rest)
    return np.array(rows, dtype=np.int64)


def plumbing_of(knot):
    """The plumbing matrix of a Montesinos knot, for S or its mirror image. None for other knots."""
    from .obstructions import _determinant
    notation = _montesinos().get(knot.name, "")
    if not re.fullmatch(r"K\([-/;\d]+\)", notation):
        return None
    G = plumbing([Fraction(x) for x in notation[2:-1].split(";")])
    assert np.linalg.eigvalsh(G.astype(float)).min() > 0 and round(np.linalg.det(G)) == _determinant(knot), knot.name
    return G


def _unoriented(knot):
    """(moduli, table of 4 det d, Greene's reduced term) for S or its mirror image."""
    from .obstructions import _determinant, _sharp_table
    greene = json.loads(GREENE.read_text())
    det = _determinant(knot)
    if knot.name in greene:
        entry = greene[knot.name]
        values = [Fraction(4 * det * v, entry["denominator"]) for v in entry["values"]]
        assert all(v.denominator == 1 for v in values)
        moduli = tuple(entry["moduli"])
        return moduli, np.array([int(v) for v in values], dtype=np.int64).reshape(moduli or (1,)), entry.get("reduced", 0)
    G = plumbing_of(knot)
    return G if G is None else (*_sharp_table(G, det), 0)


def is_quadratic(moduli, table, det):
    """Whether the values modulo 2 form a quadratic function on the group."""
    size = np.array(moduli or (1,))
    g = np.array(list(product(*map(range, size))))

    def at(x):
        return table[tuple((x % size).T)]

    return all(((at(g + h) + at(g - h) - 2 * at(g) - 2 * at(h[None]) + 2 * table.flat[0]) % (8 * det) == 0).all()
               for h in g)


def residues(knot):
    """Values modulo 2, with multiplicity, from an indefinite Goeritz matrix of the diagram."""
    from .obstructions import _determinant, _matrices, _smith
    G, det = _matrices(knot)[0], _determinant(knot)
    adj = np.rint(np.linalg.inv(G.astype(float)) * det).astype(np.int64)
    sigma = int(np.sign(np.linalg.eigvalsh(G.astype(float))).sum())
    U, d = _smith(G)
    inverse = np.rint(np.linalg.inv(np.array(U, dtype=float))).astype(np.int64)
    # Classes z of the cokernel. A characteristic covector in each: z + G w with the right parity.
    parity = np.array(list(product((0, 1), repeat=len(G))), dtype=np.int64)
    out = Counter()
    for t in product(*map(range, d)):
        z = inverse @ np.array(t, dtype=np.int64)
        xi = z + parity @ G
        xi = xi[((xi - np.diag(G)) % 2 == 0).all(axis=1)][0]
        out[int(xi @ adj @ xi - sigma * det) % (8 * det)] += 1
    return out


def bracket_slope(pd):
    """V'(-1) / V(-1) for the Jones polynomial V of the diagram."""
    from .diagrams import over_enters_at_b
    n, total = len(pd), Counter()
    for state in product((0, 1), repeat=n):
        parent = list(range(2 * n + 1))

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        loops = 2 * n
        for (a, b, c, d), s in zip(pd, state):
            for x, y in (((a, b), (c, d)) if s else ((a, d), (b, c))):
                x, y = find(x), find(y)
                if x != y:
                    parent[x], loops = y, loops - 1
        total[n - 2 * sum(state), loops - 1] += 1
    bracket = Counter()
    for (power, loops), count in total.items():
        poly = Counter({power: count})
        for _ in range(loops):
            step = Counter()
            for p, c in poly.items():
                step[p + 2] -= c
                step[p - 2] -= c
            poly = step
        bracket.update(poly)
    writhe = sum(1 if over_enters_at_b(x, 2 * n) else -1 for x in pd)
    # V(t) = (-A)^(-3 writhe) <D> with t = A^-4.
    jones = {}
    for p, c in bracket.items():
        if c:
            e, rest = divmod(-(p - 3 * writhe), 4)
            assert rest == 0
            jones[e] = c * (-1) ** (writhe % 2)
    assert sum(jones.values()) == 1  # V(1) = 1
    value = sum(c * (-1) ** (e % 2) for e, c in jones.items())
    slope = -sum(c * e * (-1) ** (e % 2) for e, c in jones.items())
    return Fraction(slope, value)


def casson_walker_sum(knot):
    """Sum of 4 det d over all structures, plus the reduced term. Zero for the unknot."""
    from .obstructions import _determinant
    det = _determinant(knot)
    return 4 * det * det * (-Fraction(knot.signature, 4) - bracket_slope(knot.pd) / 6)


@lru_cache(None)
def table(knot):
    """(moduli, 4 det d) for the knot as KnotInfo draws it, or None if unsupported."""
    from .obstructions import _determinant
    found = _unoriented(knot)
    if found is None:
        return None
    moduli, values, reduced = found
    det = _determinant(knot)
    assert is_quadratic(moduli, values, det), knot.name
    target = residues(knot)
    fits = [e for e in (1, -1) if Counter((e * values.ravel() % (8 * det)).tolist()) == target]
    if knot.name not in NOT_L_SPACES:
        total = int(values.sum()) + 4 * det * reduced
        fits = [e for e in fits if e * total == casson_walker_sum(knot)]
    assert fits, f"{knot.name}: values do not match the diagram"
    if len(fits) == 2 and sorted(values.ravel()) != sorted(-values.ravel()):
        return None
    return moduli, fits[0] * values
