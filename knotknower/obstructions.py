"""Lower bounds for u(A # B) from the double branched cover S of the sum.

Suppose K is undone by changing p positive and n negative crossings, r = p + n.
Then S is surgery on r curves with linking matrix Q/2, where Q = I mod 2,
|det Q| = det K, and Q has n - sigma/2 negative eigenvalues (Cochran-Lickorish;
Owens, arXiv:math/0506485, Theorem 3). For each (p, n) we try to rule Q out.

1. Linking form. If H_1(S) needs r generators at an odd prime q, then q divides
   Q, so the linking form fixes the square class of det Q at q. Lickorish did
   r = 1, Stoimenow (arXiv:math/0405076) more.
2. Correction terms (Owens, Theorem 5). If r is 2 or 3 and n = sigma/2, then Q is
   definite and its d-invariant inequality must hold. d adds
   under sums. For alternating knots d comes from Goeritz matrices, and for the
   others from nonalternating.py.

If every (p, n) allowed by the signature, tau and s is ruled out, u > r.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product

import numpy as np

from . import nonalternating
from .bounds import EPS, _value
from .goeritz import signature_terms, vectors


def _det(matrix):
    """Exact determinant of an integer matrix."""
    a, n, value = [[Fraction(int(x)) for x in row] for row in matrix], len(matrix), Fraction(1)
    for c in range(n):
        pivot = next((r for r in range(c, n) if a[r][c]), None)
        if pivot is None:
            return 0
        if pivot != c:
            a[c], a[pivot], value = a[pivot], a[c], -value
        value *= a[c][c]
        for r in range(c + 1, n):
            f = a[r][c] / a[c][c]
            for k in range(c, n):
                a[r][k] -= f * a[c][k]
    return int(value)


def _colourings(pd):
    """Goeritz matrices of both colourings. Each bounds S when sigma = sign(G) - correction."""
    for shift in (0, 1):
        V, eta = vectors(pd, shift)
        yield V.T @ (eta[:, None] * V), int(eta @ signature_terms(pd, eta))


@lru_cache(None)
def _matrices(knot):
    out = list(_colourings(knot.pd))
    for G, correction in out:
        signs = np.sign(np.linalg.eigvalsh(G.astype(float))).sum()
        assert int(signs) - correction == knot.signature, knot.name
    return [G for G, _ in out]


# --- 1. linking form ---------------------------------------------------------

def _legendre(a, q):
    return 1 if pow(a % q, (q - 1) // 2, q) == 1 else -1


@lru_cache(None)
def _local(knot, q):
    """(rank, v, c): G over the q-adics is diag(units, q^e u); v = sum of e, c = product of (u/q)."""
    G = [[Fraction(int(x)) for x in row] for row in _matrices(knot)[0]]

    def val(x):
        k, a, b = 0, x.numerator, x.denominator
        while a % q == 0:
            a, k = a // q, k + 1
        while b % q == 0:
            b, k = b // q, k - 1
        return k

    rank = total = 0
    character = 1
    while G:
        n = len(G)
        v, _, i, j = min((val(G[i][j]), i != j, i, j) for i in range(n) for j in range(n) if G[i][j])
        if i != j:  # make the smallest valuation appear on the diagonal
            for k in range(n):
                G[i][k] += G[j][k]
            for k in range(n):
                G[k][i] += G[k][j]
            continue
        d = G[i][i]
        if v:
            unit = d / Fraction(q) ** v
            rank, total = rank + 1, total + v
            character *= _legendre(unit.numerator * unit.denominator, q)
        rest = [k for k in range(n) if k != i]
        G = [[G[a][b] - G[a][i] * G[i][b] / d for b in rest] for a in rest]
    return rank, total, character


@lru_cache(None)
def _odd_primes(d):
    return [q for q in range(3, d + 1, 2) if d % q == 0 and all(q % p for p in range(3, int(q ** 0.5) + 1, 2))]


def linking_excludes(summands, p, n):
    r, sigma = p + n, sum(e * k.signature for k, e in summands)
    det = 1
    for k, _ in summands:
        det *= _determinant(k)
    for q in _odd_primes(det):  # at other primes the rank is 0
        rank = total = 0
        character = 1
        for k, e in summands:
            a, v, c = _local(k, q)
            rank, total, character = rank + a, total + v, character * c * _legendre(e, q) ** a
        if rank > r:
            return True
        if rank == r:
            sign = (-1) ** ((n - sigma // 2) % 2)
            if _legendre(2, q) ** r * character != _legendre(sign * (det // q ** total), q):
                return True
    return False


# --- 2. correction terms -----------------------------------------------------

@lru_cache(None)
def _determinant(knot):
    return abs(_det(_matrices(knot)[0]))


def _smith(G):
    """(U, d) with U G V = diag(d) for unimodular U, V."""
    a = [list(map(int, row)) for row in G]
    n = len(a)
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        while True:
            entries = [(abs(a[i][j]), i, j) for i in range(c, n) for j in range(c, n) if a[i][j]]
            _, i, j = min(entries)
            a[c], a[i], U[c], U[i] = a[i], a[c], U[i], U[c]
            for row in a:
                row[c], row[j] = row[j], row[c]
            for i in range(c + 1, n):
                f = a[i][c] // a[c][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[c])]
                U[i] = [x - f * y for x, y in zip(U[i], U[c])]
            for j in range(c + 1, n):
                f = a[c][j] // a[c][c]
                for row in a:
                    row[j] -= f * row[c]
            if not any(a[i][c] or a[c][i] for i in range(c + 1, n)):
                break
    return U, [abs(a[i][i]) for i in range(n)]


def _sharp_table(G, det):
    """(moduli, table): 4 det d for the boundary of a sharp positive definite form G."""
    inverse = np.rint(np.linalg.inv(G.astype(float)) * det).astype(np.int64)
    assert (inverse @ G == det * np.eye(len(G), dtype=int)).all()
    U, d = _smith(G)
    keep = [i for i, m in enumerate(d) if m > 1]
    moduli = tuple(d[i] for i in keep)
    # The minimum over a class is reached with |xi_i| <= G_ii (Ozsvath-Szabo).
    xi = np.array(list(product(*(range(-g, g + 1, 2) for g in np.diag(G)))), dtype=np.int64)
    values = np.einsum("ai,ij,aj->a", xi, inverse, xi, optimize=True) - len(G) * det
    where = tuple((xi @ np.array(U[i], dtype=np.int64)) % d[i] for i in keep)
    table = np.full(moduli or (1,), np.iinfo(np.int64).max)
    np.minimum.at(table, where or (np.zeros(len(xi), int),), values)
    assert table.max() < np.iinfo(np.int64).max
    return moduli, table


@lru_cache(None)
def corrections(knot, sign):
    """(moduli, table): 4 det(K) d(S, g) for g in H_1 = product of Z/m, the spin structure at 0."""
    G = next((sign * M for M in _matrices(knot)
              if np.all(np.linalg.eigvalsh((sign * M).astype(float)) > 0)), None)
    if G is None:
        found = nonalternating.table(knot)
        return found and (found[0], sign * found[1])
    det = _determinant(knot)
    moduli, table = _sharp_table(G, det)
    assert table.flat[0] == -det * sign * knot.signature, "orientation convention"
    return moduli, table


@lru_cache(None)
def _unimodular(r):
    """Integer matrices of determinant +-1, one for each class modulo 2."""
    start = np.eye(r, dtype=np.int64)
    found, queue = {(start % 2).tobytes(): start}, [start]
    while queue:
        P = queue.pop()
        for i in range(r):
            for j in range(r):
                if i != j:
                    N = P.copy()
                    N[i] += N[j]
                    if (N % 2).tobytes() not in found:
                        found[(N % 2).tobytes()] = N
                        queue.append(N)
    return list(found.values())


@lru_cache(None)
def _basis(parity):
    """P with P Q P^T = I mod 2, for Q with the given parities. None if there is none."""
    r = len(parity)
    Q = np.array(parity)
    return next((P for P in _unimodular(r) if ((P @ Q @ P.T - np.eye(r, dtype=int)) % 2 == 0).all()), None)


@lru_cache(64)
def _forms(det, r):
    """[(Q, P, n)]: positive definite Q of rank 2 or 3 and determinant det, one or
    more per class, such that P Q P^T = I mod 2 with n diagonal entries 3 mod 4.

    Orthogonal matrices over F_2 of size 2 and 3 are permutations, so n and the
    test below depend only on the class of Q. Every class has a basis with
    a <= b <= c, 2|x|, 2|y| <= a, 2|z| <= b, x >= 0 and, for r = 3, abc <= 2 det.
    """
    found = []
    if r == 2:
        for a in range(1, int((4 * det / 3) ** 0.5) + 1):
            for x in range(a // 2 + 1):
                b, rest = divmod(det + x * x, a)
                if rest == 0 and b >= a:
                    found.append([[a, x], [x, b]])
    else:
        a = 1
        while a ** 3 <= 2 * det:
            b = a
            while a * b * b <= 2 * det:
                x, y, z = np.meshgrid(np.arange(a // 2 + 1), np.arange(-(a // 2), a // 2 + 1),
                                      np.arange(-(b // 2), b // 2 + 1), indexing="ij")
                minor = a * b - x * x
                c, rest = np.divmod(det + a * z * z + b * y * y - 2 * x * y * z, minor)
                for x, y, z, c in zip(*(v[(rest == 0) & (c >= b)].tolist() for v in (x, y, z, c))):
                    found.append([[a, x, y], [x, b, z], [y, z, c]])
                b += 1
            a += 1
    out = []
    for Q in found:
        P = _basis(tuple(tuple(v % 2 for v in row) for row in Q))
        if P is not None:
            Q = np.array(Q, dtype=np.int64)
            out.append((Q, P, int((np.diag(P @ Q @ P.T) % 4 == 3).sum())))
    return out


def _grid(sizes):
    axes = [np.arange(-m, m + 1) for m in sizes]
    return np.stack(np.meshgrid(*axes, indexing="ij"), -1).reshape(-1, len(sizes))


def _realised(Q, P, det, residues, table, moduli):
    """Does some isomorphism satisfy Owens' inequality and congruence for this form?

    Completing the square in Owens' matrix of rank 2r, a class z in Z^r / Q has
    the values (z Q^-1 z + k - r) / 2, where k counts the i with z_i + m_i odd and
    Q_ii = 2 m_i - 1, in the basis where Q = I mod 2.
    """
    r = len(Q)
    adj = np.rint(np.linalg.inv(Q.astype(float)) * det).astype(np.int64)
    assert (adj @ Q == det * np.eye(r, dtype=int)).all()
    half = (np.diag(P @ Q @ P.T) + 1) // 2

    def energy(z):  # 4 det times the value above
        k = ((z @ P.T + half) % 2).sum(axis=-1)
        return 2 * np.einsum("...i,ij,...j->...", z, adj, z) + 2 * det * (k - r)

    unit = np.eye(r, dtype=np.int64)
    period, size, flat = 8 * det, np.array(moduli), table.ravel()
    choices = []
    for e in unit:
        where = residues.get(int(energy(e)) % period)
        if where is None:
            return False
        choices.append(np.stack(np.unravel_index(where, moduli), -1))
    small, large = _grid([2] * r), None
    small_levels = energy(small)

    def fits(z, levels, images):
        d = flat[np.ravel_multi_index(tuple((z @ images % size).T), moduli)]
        return (levels >= d).all()

    def extend(images):
        nonlocal large
        i = len(images)
        if i == r:
            images = np.array(images)
            if not fits(small, small_levels, images):
                return False
            if large is None:
                box = _grid(np.minimum(np.diag(Q) + 1, det))
                large = box, energy(box)
            return bool(fits(*large, images))
        good = choices[i]
        for j, g in enumerate(images):
            index = np.ravel_multi_index(tuple(((good + g) % size).T), moduli)
            good = good[flat[index] % period == int(energy(unit[i] + unit[j])) % period]
        return any(extend(images + [h]) for h in good)

    return extend([])


def corrections_exclude(summands, p, n):
    """Owens' obstruction for 2 or 3 changes. Needs n = sigma/2 or, for the mirror, p = -sigma/2."""
    sigma, r = sum(e * k.signature for k, e in summands), p + n
    if r not in (2, 3):
        return False
    if n != sigma // 2:
        if p != -sigma // 2:
            return False
        summands, p, n = [(k, -e) for k, e in summands], n, p
    parts = [corrections(k, e) for k, e in summands]
    if None in parts:
        return False
    dets = [_determinant(k) for k, _ in summands]
    det = int(np.prod(dets))
    if det == 1:
        return False
    moduli = sum((m for m, _ in parts), ())
    table = np.zeros((), dtype=np.int64)
    for (m, t), d in zip(parts, dets):
        table = np.add.outer(table, t * (det // d))
    return table_excludes(moduli, table, det, r, n)


def table_excludes(moduli, table, det, r, n):
    """The same, from the table of 4 det d for a knot or sum with signature 2n, and r changes, n of them negative."""
    residues = {}
    for i, value in enumerate((table.ravel() % (8 * det)).tolist()):
        residues.setdefault(value, []).append(i)
    residues = {v: np.array(where) for v, where in residues.items()}
    return not any(_realised(Q, P, det, residues, table, moduli)
                   for Q, P, count in _forms(det, r) if count == n)


# --- combination -------------------------------------------------------------

def patterns(summands, r):
    """The (p, n) with p + n = r that the signature function, tau and s allow."""
    values = [0, sum(e * k.tau for k, e in summands), sum(e * k.s for k, e in summands) / 2,
              -sum(e * k.signature for k, e in summands) / 2]
    cuts = sorted({0.0, 1.0} | {c for k, _ in summands for c, _ in k.steps})
    for left, right in zip(cuts, cuts[1:]):
        if right - left > EPS:
            values.append(-sum(e * _value(k.steps, (left + right) / 2) for k, e in summands) / 2)
    return [(p, r - p) for p in range(r + 1) if p >= max(values) - EPS and r - p >= -min(values) - EPS]


def excludes(summands, r):
    """Which methods rule out unknotting in exactly r changes: a string, or None if they do not."""
    used = set()
    for p, n in patterns(summands, r):
        if linking_excludes(summands, p, n):
            used.add("linking form")
        elif corrections_exclude(summands, p, n):
            used.add("correction terms")
        else:
            return None
    return " + ".join(sorted(used)) or "signature/tau/s"
