"""Goeritz matrices, used to discard most crossing changes without simplifying.

G = sum over crossings of eta * v v^T, where v is the difference of the two white
faces that meet there. A crossing change only flips eta, so one diagram gives
the matrices for every choice of changes at once.
"""
from functools import lru_cache
from math import gcd

import numpy as np
import snappy

from .diagrams import over_enters_at_b


def vectors(pd, shift=0):
    """(V, eta): one row of V and one sign per crossing. |det(V^T eta V)| = det(K)."""
    n = len(pd)
    parent = {(i, p): (i, p) for i in range(n) for p in range(4)}

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    ends = {}
    for i, crossing in enumerate(pd):
        for p, e in enumerate(crossing):
            ends.setdefault(e, []).append((i, p))
    for (i, p), (j, q) in ends.values():
        parent[find((i, p))] = find((j, (q - 1) % 4))
        parent[find((i, (p - 1) % 4))] = find((j, q))
    face = {c: find(c) for c in parent}
    # Colour faces: opposite corners of a crossing agree, neighbours differ.
    colour, stack = {face[0, 0]: 0}, [face[0, 0]]
    corners = {}
    for c, f in face.items():
        corners.setdefault(f, []).append(c)
    while stack:
        f = stack.pop()
        for i, p in corners[f]:
            for q in range(4):
                g, value = face[i, q], (colour[f] + p + q) % 2
                if g not in colour:
                    colour[g] = value
                    stack.append(g)
                assert colour[g] == value
    white = min((0, 1), key=lambda c: sum(v == c for v in colour.values()))
    white = (white + shift) % 2  # shift = 1 uses the other colouring
    index = {f: k for k, f in enumerate(f for f in corners if colour[f] == white)}
    V, eta = np.zeros((n, len(index)), int), np.zeros(n, int)
    for i in range(n):
        start = 0 if colour[face[i, 0]] == white else 1
        eta[i] = 1 if start == 0 else -1
        V[i, index[face[i, start]]] += 1
        V[i, index[face[i, start + 2]]] -= 1
    return V[:, 1:], eta


@lru_cache(None)
def _squares(d):
    return frozenset(k * k % d for k in range(d))


def _may_have_u_one(adjugate, d):
    """Lickorish: if u <= 1 the linking form is cyclic with a value +-2/d."""
    if d == 1:
        return True
    common = d
    for x in adjugate.flat:
        common = gcd(common, int(x))
    if common > 1:
        return False
    for i, row in enumerate(adjugate):
        divisor = d
        for x in row:
            divisor = gcd(divisor, int(x))
        if divisor == 1:  # this basis element generates, with self-linking a/d
            a = int(adjugate[i, i]) % d
            return any(a * s % d in (2 % d, -2 % d) for s in _squares(d))
    return True


def signature_terms(pd, eta):
    """Which crossings enter the Gordon-Litherland correction to the signature."""
    # Corners 0 and 2 are white when eta = 1. Both strands enter at corner 0 or 2
    # exactly when the over strand enters at label b.
    return np.array([over_enters_at_b(x, 2 * len(pd)) != (e == 1) for x, e in zip(pd, eta)])


def signatures(pd, sets):
    """Signature after each choice of changes, in KnotInfo's sign convention."""
    V, eta = vectors(pd)
    signs = _signs(eta, sets)
    values = np.linalg.eigvalsh(_matrices(V, signs))
    return np.sign(values).sum(axis=1).astype(int) - signs @ signature_terms(pd, eta)


def _signs(eta, sets):
    signs = np.tile(eta, (len(sets), 1))
    for row, chosen in zip(signs, sets):
        row[list(chosen)] *= -1
    return signs


def _matrices(V, signs):
    return np.einsum("ci,sc,cj->sij", V, signs, V, optimize=True).astype(float)


def surviving(pd, sets):
    """The members of sets that could leave a knot with u <= 1, each with its determinant."""
    sets = [s for s, value in zip(sets, signatures(pd, sets)) if abs(value) <= 2]
    if not sets:
        return []
    V, eta = vectors(pd)
    G = _matrices(V, _signs(eta, sets))
    dets = np.rint(np.linalg.det(G)).astype(int)
    out = []
    inverses = np.linalg.inv(G)  # a knot has odd, so nonzero, determinant
    for chosen, d, inverse in zip(sets, dets, inverses):
        if _may_have_u_one(np.rint(inverse * d).astype(int), abs(int(d))):
            out.append((chosen, abs(int(d))))
    return out


CIRCLE = np.exp(1j * np.pi * np.linspace(0.03, 1, 45))


def circle_signature(pd):
    """The largest |Tristram-Levine signature| at 45 points of the unit circle, -1 among them. At most 2 u."""
    seifert = np.array(snappy.Link([list(c) for c in pd]).seifert_matrix(), dtype=float)
    if not seifert.size:
        return 0
    forms = (1 - CIRCLE)[:, None, None] * seifert + (1 - CIRCLE.conj())[:, None, None] * seifert.T
    values = np.linalg.eigvalsh(forms)
    return int(abs((values > 1e-7).sum(1) - (values < -1e-7).sum(1)).max())
