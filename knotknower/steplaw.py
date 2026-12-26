"""Which infinite families can come undone at all? The step law as a filter (docs/step-law.md).

    python -m knotknower.steplaw 5_2 6_1 --cost 2 11
    python -m knotknower.steplaw --known

A family is a sum K(s) # N(r + x(n)) as in `clasp.py` and `spot.py`, with a row of n twists innermost in x. After the clasp is undone, the
middle knot has determinant |a n + b|. If the rest of the route is the same for every n and leaves the row alone, then

- one more change is enough only if a is twice a square,
- two more changes are enough only if +b or -b, with one sign for all p, is a square modulo every odd prime p that divides a just once and
  does not divide b. The one way out is that p divides the determinants of the next stage for every n.
"""
import argparse
from fractions import Fraction
from math import gcd, isqrt

HALF = Fraction(1, 2)
KNOWN = {  # name: (s, r, outer entries of x, partner's last entry n with sign -1)
    "3_1 # R": (Fraction(-1, 3), HALF, (4, 4, 1, 2)),
    "4_1 # K": (Fraction(-2, 5), Fraction(0), (3, 3, 3, 2)),
    "4_1 # L": (Fraction(-2, 5), Fraction(0), (4, 5, 2)),
    "4_1 # T": (Fraction(-2, 5), HALF, (3, 2, 3, 2)),
    "5_1 # P": (Fraction(-1, 5), HALF, (2, 4, 1, 2)),
    "5_1 # Q": (Fraction(-1, 5), HALF, (2, 2, 1, 2, 1, 2)),
    "6_2 # V": (Fraction(-4, 11), Fraction(0), (2, 1, 1, 1, 1, 4)),
}


def lines(s, r, outer, sign=1):
    """((p, q), (a, b)): the partner has determinant |p n + q| and the middle knot |a n + b|.

    x(n) = c0 + 1/(c1 + 1/(... + 1/(sign n))) for outer = (c0, c1, ...).
    """
    top, low = (sign, 0), (0, 1)  # x = (top . (n, 1)) / (low . (n, 1))
    for c in reversed(outer):
        top, low = tuple(c * t + w for t, w in zip(top, low)), top
    inner = 1 / (HALF + s)
    partner = tuple(r.numerator * w + r.denominator * t for t, w in zip(top, low))
    middle = tuple(inner.numerator * r.denominator * w + inner.denominator * p for w, p in zip(low, partner))
    return partner, middle


def root(one, two):
    """t with |a b' - a' b| = 2 t^2, or None."""
    value = abs(one[0] * two[1] - one[1] * two[0])
    t = isqrt(value // 2)
    return t if 2 * t * t == value else None


def factors(n):
    n, out, p = abs(n), {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def one_more(line):
    return line[0] != 0 and root(line, (0, 1)) is not None


def two_more(line):
    a, b = line
    primes = [p for p, k in factors(a).items() if p > 2 and k == 1 and b % p]
    return any(all(pow(sign * b, (p - 1) // 2, p) == 1 for p in primes) for sign in (1, -1))


def count(knot, r, costs):
    """(families, those that pass for one more change, those that pass for two more) with the fixed knot (g, a)."""
    from .spot import rows
    from .twobridge import same
    g, a0 = knot
    total = first = second = 0
    for a in range(-(g // 2), 0):
        if gcd(a, g) > 1 or not same(g, a % g, a0):
            continue
        for cost in range(costs[0], costs[1] + 1):
            for outer, sign, _ in rows(cost):
                _, middle = lines(Fraction(a, g), r, outer, sign)
                if middle[0] and middle[0] % 2 == 0 and middle[1] % 2:  # a knot for every n
                    total, first, second = total + 1, first + one_more(middle), second + two_more(middle)
    return total, first, second


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("knots", nargs="*")
    ap.add_argument("--known", action="store_true", help="show the known families")
    ap.add_argument("--cost", type=int, nargs=2, default=(2, 11), help="smallest and largest sum of the outer entries")
    args = ap.parse_args()
    if args.known:
        for name, (s, r, outer) in KNOWN.items():
            partner, middle = lines(s, r, [-c for c in outer], -1)
            first = root(tuple(s.denominator * p for p in partner), middle)
            print(name, "partner", partner, "middle", middle, "first t", first, "passes for two more:", two_more(middle))
    from .clasp import two_bridge
    for name in args.knots:
        for r in (Fraction(0), HALF, Fraction(1, 3), Fraction(2, 5)):
            print(name, "r =", r, "families %d, one more change %d, two more %d" % count(two_bridge()[name], r, args.cost))


if __name__ == "__main__":
    main()
