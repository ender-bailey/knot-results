"""u(A # B) >= the number of generators the Alexander module needs modulo q.

u crossing changes present the Alexander module with u generators (Nakanishi).
So for each prime q and irreducible f, the number of invariant factors of
V - t V^T over F_q[t] divisible by f is at most u. These counts add under #.
This is stronger than counting generators of cyclic branched covers.

Polynomials over F_q are lists of coefficients, lowest degree first.
"""
from ast import literal_eval
from functools import lru_cache
from itertools import product

from database_knotinfo import link_list

PRIMES = tuple(p for p in range(2, 120) if all(p % d for d in range(2, p)))


@lru_cache(None)
def _seifert():
    return {r["name"]: literal_eval(r["seifert_matrix"].replace("{", "[").replace("}", "]"))
            for r in link_list()
            if str(r["crossing_number"]).isdigit() and 3 <= int(r["crossing_number"]) <= 10}


def _trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def _submul(a, f, b, q):
    """a - f b"""
    out = a + [0] * (len(f) + len(b) - 1 - len(a) if f and b else 0)
    for i, x in enumerate(f):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] - x * y) % q
    return _trim(out)


def _divmod(a, b, q):
    a, inverse, out = a[:], pow(b[-1], -1, q), [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        c, shift = a[-1] * inverse % q, len(a) - len(b)
        out[shift] = c
        for i, y in enumerate(b):
            a[shift + i] = (a[shift + i] - c * y) % q
        _trim(a)
    return _trim(out), a


def _gcd(a, b, q):
    while b:
        a, b = b, _divmod(a, b, q)[1]
    return a


def _smith(M, q):
    diagonal, n = [], len(M)
    for c in range(n):
        while True:
            _, i, j = min((len(M[i][j]), i, j) for i in range(c, n) for j in range(c, n) if M[i][j])
            M[c], M[i] = M[i], M[c]
            for row in M:
                row[c], row[j] = row[j], row[c]
            clean = True
            for i in range(c + 1, n):
                f, rest = _divmod(M[i][c], M[c][c], q)
                M[i] = [_submul(x, f, y, q) for x, y in zip(M[i], M[c])]
                clean &= not rest
            for j in range(c + 1, n):
                f, rest = _divmod(M[c][j], M[c][c], q)
                for row in M:
                    row[j] = _submul(row[j], f, row[c], q)
                clean &= not rest
            if clean:
                bad = next((i for i in range(c + 1, n) for j in range(c + 1, n)
                            if _divmod(M[i][j], M[c][c], q)[1]), None)
                if bad is None:
                    break
                M[c] = [_submul(x, [q - 1], y, q) for x, y in zip(M[c], M[bad])]
        diagonal.append(M[c][c])
    return diagonal


@lru_cache(None)
def invariant_factors(name, q):
    """Non-unit invariant factors over F_q[t, 1/t], largest first."""
    V = _seifert()[name]
    M = [[_trim([V[i][j] % q, -V[j][i] % q]) for j in range(len(V))] for i in range(len(V))]
    out = []
    for f in reversed(_smith(M, q)):
        while f[0] == 0:  # t is a unit
            f = f[1:]
        if len(f) > 1:
            out.append(f)
    return out


@lru_cache(None)
def module_rank(*names):
    """Lower bound for u of the connected sum of the named knots. Mirrors do not matter."""
    best = 0
    for q in PRIMES:
        tables = [invariant_factors(name, q) for name in names]
        if sum(map(len, tables)) <= best:
            continue
        for counts in product(*(range(len(t) + 1) for t in tables)):
            common = []
            for table, k in zip(tables, counts):
                if k:  # f divides k invariant factors exactly when it divides the k-th
                    common = _gcd(table[k - 1], common, q)
            if len(common) > 1:
                best = max(best, sum(counts))
    return best
