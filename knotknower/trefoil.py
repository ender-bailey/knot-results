"""Partners of 3_1 and 4_1 that are not two-bridge: which of them need three changes?

    python -m knotknower.trefoil

R(X) is the published partner of the trefoil (arXiv:2611.29233) with a tangle X in place of its row of
twists. If the closure D(X) is the unknot, 3 changes undo 3_1 # R(X) (knotknower/ball.py). So the sum fails to add
as soon as u(R(X)) >= 3. The double cover of R(X) is surgery with slope (104N + 37)/104 on a knot J, and N is a whole
number. N = m and J = unknot give the published two-bridge knots.
The published partners of 4_1 (arXiv:2603.07955) work the same way, with slope (76N + 33)/76,
and so do our own partners L and T of 4_1, with slopes (46N + 21)/46 and (94N + 41)/94.

Here J is a torus knot T(a, a+1), up to mirror image, and R(X) is a Montesinos knot. Its double cover bounds a
star-shaped plumbing that gives the correction terms (Ozsvath and Szabo, arXiv:math/0203265). Owens'
obstruction then rules out 2 changes, or does not. See docs/families.md.
"""
from fractions import Fraction
from math import ceil

import numpy as np

from . import obstructions
from .nonalternating import plumbing

TREFOIL, FIGURE_EIGHT = (104, 37), (76, 33)  # the slope is N + second/first
NEW_FIGURE_EIGHT, THIRD_FIGURE_EIGHT = (46, 21), (94, 41)


def chain(fraction):
    """Positive definite chain with p/q = a - 1/(b - 1/...)."""
    entries = []
    while True:
        a = ceil(fraction)
        entries.append(a)
        if a == fraction:
            break
        fraction = 1 / (a - fraction)
    n = len(entries)
    return np.diag(entries) - np.eye(n, k=1, dtype=int) - np.eye(n, k=-1, dtype=int)


def form(number, a=None, sign=1, base=TREFOIL):
    """The plumbing for N = number. a=None: the two-bridge knot. Otherwise the arms -sign/a and sign/(a + 1)."""
    q, rest = base
    if a is None:
        return chain(Fraction(q * number + rest, q))
    twists = number + sign * a * (a + 1)
    return plumbing([Fraction(-sign, a), Fraction(sign, a + 1), Fraction(q, q * twists + rest)])


def correction_terms(number, a=None, sign=1, base=TREFOIL):
    """(moduli, table of 4 det d) for N >= 0, turned so that the knot has signature -4."""
    G, det = form(number, a, sign, base), base[0] * number + base[1]
    if round(np.linalg.det(G)) != det or np.linalg.eigvalsh(G.astype(float)).min() <= 0:
        raise AssertionError("wrong plumbing")
    if sum(2 * G[i][i] < abs(G[i]).sum() for i in range(len(G))) > 1:
        raise AssertionError("too many bad vertices")
    moduli, table = obstructions._sharp_table(G, det)
    if table.flat[0] != 4 * det:
        table = -table
    assert table.flat[0] == 4 * det, "the signature is not of size 4"
    return moduli, table


def needs_three(number, a=None, sign=1, base=TREFOIL):
    """True if Owens' obstruction rules out 2 changes for the partner. False means that it does not decide."""
    moduli, table = correction_terms(number, a, sign, base)
    det = base[0] * number + base[1]
    return obstructions.table_excludes(moduli, -table, det, 2, 2)  # for the mirror image, with signature 4


if __name__ == "__main__":
    for name, base in (("3_1", TREFOIL), ("4_1", FIGURE_EIGHT)):
        print(f"Partners of {name}. N, then: two-bridge, T(2, 3) with one mirror form, T(2, 3) with the other for N >= 6")
        for number in range(0, 10, 1 if base == TREFOIL else 2):  # odd N has another signature for 4_1
            row = [needs_three(number, base=base), needs_three(number, 2, 1, base)]
            if number > 5:
                row.append(needs_three(number, 2, -1, base))
            print(number, *("at least 3" if x else "not decided" for x in row), sep=" | ")
