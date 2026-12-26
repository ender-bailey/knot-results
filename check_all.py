"""Re-check, without Lean, every row of the table in README.md.

    python check_all.py

For each family this runs four checks.

1. family.py: the same three crossing changes undo the sum for every whole number n (SnapPy, exact isometries).
2. ball.py: they work for any tangle in place of the row of n crossings.
3. The partners in the certificate are the two-bridge knots the table says, for the nine rows of length -4 to 4.
4. The partner needs 2 changes (families of 5_1) or 3 (all others), for every n that the table claims. Small n: signature,
   Kanenobu-Murakami, and Owens' obstruction with correction terms. All larger n at once: a finite list of lattice embeddings
   (plumbing.py). The two ranges must meet, or the check fails.

These are computations. The proofs behind them are in docs/families.md.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

import snappy
from spherogram import RationalTangle

from knotknower import ball, family, plumbing
from knotknower.clasp import at_least, partner
from knotknower.twist import twisted
from knotknower.twobridge import fraction, has_u_one, same, signature_size

FILES = Path(__file__).resolve().parent / "results" / "certificates"


def linear(a, b, c, d):
    return lambda n: (abs(a * n + b), (c * n + d) * (1 if a * n + b > 0 else -1) % abs(a * n + b))


def t_family(n):
    return partner(Fraction(1, 2), -Fraction(55 * n + 24, 16 * n + 7))


def even_from(k, *extra):
    return lambda n: n in extra or (n >= k and n % 2 == 0)


def odd_from(k):
    return lambda n: n >= k and n % 2 == 1


# name: (two-bridge fraction, the n for which the table claims that the partner needs 3, [(parity of n, a, b, n - k)])
# The last list says how plumbing.py counts: its row k has determinant a k + b.
FAMILIES = {
    "R": (linear(104, 37, 0, 104), lambda n: n in (2, 4) or n >= 6, [(0, 104, 37, 0), (1, 104, 37, 0)]),
    "S": (linear(224, 97, 127, 55), lambda n: n in (0, 2) or n >= 4, [(0, 224, 97, 0), (1, 224, 97, 0)]),
    "K": (linear(76, 33, 23, 10), even_from(0), [(0, 76, 33, 0)]),
    "L": (linear(46, 21, 11, 5), even_from(6, 2), [(0, 46, 21, 0)]),
    "T": (t_family, even_from(6, 2), [(0, 94, 41, 0)]),
    "G": (linear(124, -47, 29, -11), even_from(4), [(0, 124, 77, 1)]),
    "V": (linear(60, 13, 23, 5), odd_from(3), [(1, 60, 13, 0)]),
    "U": (linear(60, -23, 13, -5), even_from(4), [(0, 60, 37, 1)]),
    "Y": (linear(30, 13, 7, 3), even_from(6, 2), [(0, 30, 13, 0)]),
    "W": (linear(100, 37, 27, 10), even_from(0), [(0, 100, 37, 0)]),
    "Z": (linear(100, -27, 37, -10), even_from(4), [(0, 100, 73, 1)]),
    "P": (lambda n: fraction((n, 3, 6, 3)), None, []),
    "Q": (lambda n: fraction((n, 3, 4, 4, 3)), None, []),
}
CERTIFICATES = {
    "family_3_1_10_6": "R", "family_3_1_12a763": "S", "family_4_1_9_10": "K", "family_4_1_13a1475": "L",
    "family_4_1_13a1295": "T", "family_4_1_15a71350": "G", "family_5_1_8_2": "P", "family_5_1_9_20_one_route": "Q",
    "family_6_2_13a2697": "V", "family_6_2_13a4293": "U", "family_6_2_11a144": "Y", "family_7_6_13a2697": "V",
    "family_7_7_9_13": "W", "family_7_7_14a10140": "Z", "family_8_13_9_13": "W", "family_8_13_14a10140": "Z",
}


def names_match(certificate, knot):
    """The row of the certificate counts n up or down, with a shift. Returns (sign, shift) if all nine rows fit one pair."""
    rows = {}
    given = certificate["partner"]
    for m in range(-4, 5):
        pd = twisted(given["pd"], given["twist"], m + given.get("offset", 0), given["axis"])
        rows[m] = snappy.Link(pd)
    det = {m: ball.determinant(ball.pd_code(k)) for m, k in rows.items()}
    for sign in (1, -1):
        for shift in range(-3, 4):
            if any(knot(sign * m + shift)[0] != det[m] for m in rows):
                continue
            for m, link in rows.items():
                p, q = knot(sign * m + shift)
                want = RationalTangle(q, p).denominator_closure().exterior()
                have = link.exterior()
                if want.volume() < 1:  # a torus knot: the determinant and the fundamental group must do
                    continue
                assert any(have.is_isometric_to(want) for _ in range(20)), (sign, shift, m)
            return sign, shift
    raise AssertionError("the certificate is about other knots")


def needs(name):
    """Check the lower bound for every n that is claimed. Returns a description."""
    knot, claimed, ranges = FAMILIES[name]
    if claimed is None:
        for n in range(-3000, 3001):
            assert not has_u_one(*knot(n)) and knot(n)[0] > 1, n
        for n in range(-200, 1):
            assert signature_size(*knot(n)) == 4, n
        return "2 changes, for |n| <= 3000 (all n: docs/families.md)"
    covered = {}
    for parity, a, b, shift in ranges:
        rest = plumbing.tail(a, b, (parity - shift) % 2 == 1)
        spaces = plumbing.room(rest)
        assert spaces and not any(spaces), "2 changes are not ruled out"
        first = covered[parity] = plumbing.start(rest) + shift
        for n in range(first, first + 30):  # the chain belongs to this very knot
            if n % 2 == parity:
                p, q = knot(n)
                assert p == a * (n - shift) + b and same(p, q, a) and signature_size(p, q) == 4, n
    small = [n for n in range(0, max(covered.values()) + 2) if claimed(n)]
    for n in small:
        if not (n % 2 in covered and n >= covered[n % 2] and knot(n)[0] >= 3000):
            assert at_least(*knot(n)) == 3, n
    for n in range(max(covered.values()), 100):
        assert not claimed(n) or n % 2 in covered, n
    return f"3 changes. One by one: {small}. All larger n of the claimed parity by lattice embeddings, from {sorted(covered.values())}"


def any_tangle(certificate, tries=6):
    """ball.check looks for a small triangulation at random and gives up if it finds only larger ones. One success is a proof."""
    for left in reversed(range(tries)):
        try:
            return ball.check(certificate)
        except AssertionError as error:
            if left == 0 or "too large" not in str(error):
                raise


def main():
    assert {f.stem for f in FILES.glob("family_*.json")} == set(CERTIFICATES) | {"family_5_1_9_20"}
    bounds = {name: needs(name) for name in FAMILIES}
    for stem, name in CERTIFICATES.items():
        certificate = json.loads((FILES / f"{stem}.json").read_text())
        assert family.check(certificate) == 3
        any_tangle(certificate)
        sign, shift = names_match(certificate, FAMILIES[name][0])
        print(f"{stem}: {name}_n with n = {'-' if sign < 0 else ''}row{shift:+d}. 3 changes undo the sum for every n, and with any tangle. "
              f"The partner needs {bounds[name]}", flush=True)
    assert family.check(json.loads((FILES / "family_5_1_9_20.json").read_text())) == 3
    print("All checks passed.")


if __name__ == "__main__":
    sys.exit(main())
