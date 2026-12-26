"""The complete linking-form test for r crossing changes, by lattice genus theory.

If K is undone by p positive and n negative changes, r = p + n, then the double
branched cover is surgery on r curves with linking matrix Q/2, where Q is an
integer symmetric r x r matrix, Q = I mod 2, |det Q| = det K, and Q has
m = n - sigma/2 negative eigenvalues (Cochran-Lickorish; Owens,
arXiv:math/0506485, Lemma 3.1 and Theorem 3). The linking form of the cover fixes
the q-adic Jordan components of Q at every odd prime q that divides det K.

obstructions.linking_excludes uses this only at primes where all r components
are divisible by q. Here we ask the full question: does any rational quadratic
form exist with these local forms at every place? By the Hasse-Minkowski
classification, it does exactly when the Hasse invariants multiply to 1. At odd
q and at infinity they are fixed by the data above. At 2, Q is an odd unimodular
lattice of known determinant, so we try every diagonal of units. If no choice at
2 fits, no such Q exists and the pattern (p, n) is impossible. If a rational form
exists, an integral lattice with these local forms exists too (every genus is
non-empty), so this is the most the linking form can say.

The same test is the case phi(t) = -1 of Friedl, Kitayama and Suzuki,
arXiv:2208.13327, Corollary 1.5, which they ran with 2 x 2 matrices only.

No assumption about the diagonal of Q modulo 4 is used.

`python -m knotknower.genus` compares this test with obstructions.linking_excludes
on every undecided pair at its current lower bound, first with the primes up to
31 that obstructions.py uses, then with all odd primes below 1000. It writes
results/genus_check.csv: the pairs where the full test rules out the current
lower bound. Takes about ten seconds on 4 cores.
"""
from fractions import Fraction
from functools import lru_cache
import argparse
import csv
from itertools import combinations, product
from multiprocessing import Pool

from . import obstructions
from .atlas import RESULTS
from .knotinfo import load
from .obstructions import _determinant, _matrices, patterns

ALL_PRIMES = tuple(p for p in range(3, 1000) if all(p % d for d in range(2, p)))


def _factor(n):
    out, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1
    if n > 1:
        out.add(n)
    return sorted(out)


def _val(x, q):
    """(valuation, unit part) of a nonzero rational."""
    a, b, k = x.numerator, x.denominator, 0
    while a % q == 0:
        a, k = a // q, k + 1
    while b % q == 0:
        b, k = b // q, k - 1
    return k, Fraction(a, b)


def _legendre(u, q):
    """Legendre symbol of a q-adic unit given as a fraction."""
    a = u.numerator * u.denominator  # same square class as u
    return 1 if pow(a % q, (q - 1) // 2, q) == 1 else -1


def hilbert(a, b, q):
    """Hilbert symbol (a, b) over Q_q, for nonzero rationals; q = 0 means the reals."""
    a, b = Fraction(a), Fraction(b)
    if q == 0:
        return -1 if a < 0 and b < 0 else 1
    alpha, u = _val(a, q)
    beta, v = _val(b, q)
    if q == 2:
        u = u.numerator * u.denominator % 8
        v = v.numerator * v.denominator % 8
        e = lambda x: (x - 1) // 2 % 2
        w = lambda x: (x * x - 1) // 8 % 2
        return (-1) ** ((e(u) * e(v) + alpha * w(v) + beta * w(u)) % 2)
    sign = (-1) ** ((alpha * beta * (q - 1) // 2) % 2)
    return sign * _legendre(u, q) ** (beta % 2) * _legendre(v, q) ** (alpha % 2)


def hasse(diagonal, q):
    out = 1
    for a, b in combinations(diagonal, 2):
        out *= hilbert(a, b, q)
    return out


@lru_cache(None)
def jordan(knot, q):
    """The q-adic diagonal entries of the Goeritz form that are not units."""
    G = [[Fraction(int(x)) for x in row] for row in _matrices(knot)[0]]
    found = []
    while G:
        n = len(G)
        v, _, i, j = min((_val(G[i][j], q)[0], i != j, i, j)
                         for i in range(n) for j in range(n) if G[i][j])
        if i != j:  # bring the smallest valuation to the diagonal
            for k in range(n):
                G[i][k] += G[j][k]
            for k in range(n):
                G[k][i] += G[k][j]
            continue
        d = G[i][i]
        if v:
            found.append(d)
        rest = [k for k in range(n) if k != i]
        G = [[G[a][b] - G[a][i] * G[i][b] / d for b in rest] for a in rest]
    return tuple(found)


@lru_cache(None)
def _two_adic(r, det8):
    """Hasse invariants of odd unimodular Z_2-forms of rank r and determinant det8 mod 8."""
    return {hasse(u, 2) for u in product((1, 3, 5, 7), repeat=r) if eval_prod(u) % 8 == det8}


def eval_prod(u):
    out = 1
    for x in u:
        out *= x
    return out


def _compare(row):
    """For one pair at its lower bound L: (row, full test, local test with primes <= 31, with all primes)."""
    knots = load()
    summands = [(knots[row["knot1"]], 1), (knots[row["knot2"]], -1 if row["mirror2"] == "yes" else 1)]
    r = int(row["lower"])
    full = excludes(summands, r)
    small = all(obstructions.linking_excludes(summands, p, n) for p, n in patterns(summands, r))
    saved = obstructions.PRIMES
    obstructions.PRIMES = ALL_PRIMES
    try:
        large = all(obstructions.linking_excludes(summands, p, n) for p, n in patterns(summands, r))
    finally:
        obstructions.PRIMES = saved
    return row, full, small, large


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    with open(RESULTS / "pairs.csv", newline="") as f:
        rows = [r for r in csv.DictReader(f) if r["status"] == "undecided"]
    with Pool(args.jobs) as pool:
        results = pool.map(_compare, rows, chunksize=200)
    differ = sum(full != large for _, full, _, large in results)
    found = [(row, small, large) for row, full, small, large in results if full]
    print(f"{len(rows)} undecided pairs. The full test rules out the current lower bound for "
          f"{len(found)}; the local test does for {sum(s for _, s, _ in found)} with primes up to 31 "
          f"and {sum(l for _, _, l in found)} with all primes below 1000. They differ on {differ}.")
    with open(RESULTS / "genus_check.csv", "w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["knot1", "knot2", "mirror2", "sum_of_u", "old_lower", "lower", "local_primes_31",
                         "local_primes_1000"])
        for row, small, large in found:
            writer.writerow([row["knot1"], row["knot2"], row["mirror2"], row["sum_of_u"], row["lower"],
                             int(row["lower"]) + 1, small, large])


def genus_excludes(summands, p, n):
    """True if no Q exists for this pattern. summands: list of (Knot, sign)."""
    r = p + n
    sigma = sum(e * k.signature for k, e in summands)
    m = n - sigma // 2
    if not 0 <= m <= r:
        return True
    D = 1
    for k, _ in summands:
        D *= _determinant(k)
    detQ = (-1) ** m * D
    total = hasse([1] * (r - m) + [-1] * m, 0)
    for q in _factor(D):
        if q == 2:
            raise ValueError("knot determinants are odd")
        entries = [Fraction(2 * e) * x for k, e in summands for x in jordan(k, q)]
        if len(entries) > r:
            return True
        rest = Fraction(detQ)
        for x in entries:
            rest /= x
        valuation, _ = _val(rest, q)
        assert valuation == 0, "determinant and Jordan form disagree"
        if len(entries) == r:
            if _legendre(rest, q) != 1:
                return True
            diagonal = entries
        else:
            diagonal = [Fraction(1)] * (r - len(entries) - 1) + [rest] + entries
        total *= hasse(diagonal, q)
    return total not in _two_adic(r, detQ % 8)


def excludes(summands, r):
    """True if every pattern (p, n) with p + n = r that the signatures allow is ruled out."""
    return all(genus_excludes(summands, p, n) for p, n in patterns(summands, r))


if __name__ == "__main__":
    main()
