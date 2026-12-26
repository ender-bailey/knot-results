"""Two-bridge knots with unknotting number 1, and the partners of 5_1.

    python -m knotknower.twobridge

[a, b, c, ...] is the continued fraction a - 1/(b - 1/(c - ...)), and K(p, q) the two-bridge knot of p/q.
K(p, q) and K(p, r) are the same up to mirror image exactly when r = +-q or +-1/q modulo p.

Kanenobu and Murakami (Proc. AMS 98, 1986): K(p, q) has u = 1 exactly when there are coprime s, t > 0
with 2st = p +- 1 and 2s^2 = +-q or +-1/q modulo p.
"""
from math import gcd, isqrt

FAMILIES = {"P": (3, 6, 3), "Q": (3, 4, 4, 3)}  # partners of 5_1: [n, *tail] for every integer n


def fraction(entries):
    """(p, q) of a continued fraction, with p > 0. q is only meaningful modulo p."""
    p, q = 1, 0
    for a in reversed(entries):
        p, q = a * p - q, p
    return (p, q) if p > 0 else (-p, -q)


def same(p, q, r):
    return (q - r) % p == 0 or (q + r) % p == 0 or (q * r - 1) % p == 0 or (q * r + 1) % p == 0


def has_u_one(p, q):
    for product in ((p - 1) // 2, (p + 1) // 2):
        for s in range(1, isqrt(product) + 1):
            # t in place of s would give 1/(2 s^2), which `same` allows as well.
            if product % s == 0 and gcd(s, product // s) == 1 and same(p, 2 * s * s, q):
                return p > 1
    return False


def even_entries(p, q):
    """The continued fraction of p/q with even entries, for odd p. q may change by a multiple of p."""
    q %= p
    if q % 2:
        q -= p
    out = []
    while q:
        a = 2 * round(p / (2 * q))
        out.append(a)
        p, q = q, a * q - p
    return out


def signature_size(p, q):
    """The plumbing of bands with even entries has a tridiagonal Seifert form with entries of size
    at least 2 on the diagonal, so its signature counts signs."""
    return abs(sum(1 if a > 0 else -1 for a in even_entries(p, q)))


if __name__ == "__main__":
    for name, tail in FAMILIES.items():
        bad = [n for n in range(-3000, 3001) if has_u_one(*fraction((n, *tail)))]
        print(f"{name}_n = {[*('n',), *tail]}: u = 1 for |n| <= 3000 at", bad or "no n")
        for n in range(-5, 6):
            p, q = fraction((n, *tail))
            print(f"  n = {n}: determinant {p}, signature of size {signature_size(p, q)}, even entries {even_entries(p, q)}")


def needs_three_with_5_1(p, q):
    """True if the linking form at the prime 5 shows u(5_1 # p/q) >= 3, for either mirror image.

    Proof: docs/families.md. False means only that this argument does not apply.
    """
    return p % 5 == 0 and q % 5 in (2, 3)
