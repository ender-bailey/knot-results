"""Planar diagram (PD) codes: crossing changes, mirrors and a chirality-aware fingerprint.

A crossing is [a, b, c, d]: the under strand runs a -> c, and the labels go
counterclockwise. This is the convention of KnotInfo and KnotTheory.
"""
import warnings

from knot_floer_homology import pd_to_hfk

warnings.filterwarnings("ignore", message="Plink failed to import tkinter")


def over_enters_at_b(crossing, n_edges):
    _, b, _, d = crossing
    return d == b + 1 or (b != d + 1 and b > d)


def change_crossing(pd, i):
    """Swap the over and under strands at crossing i."""
    a, b, c, d = pd[i]
    new = [b, c, d, a] if over_enters_at_b(pd[i], 2 * len(pd)) else [d, a, b, c]
    return [new if j == i else list(x) for j, x in enumerate(pd)]


def mirror(pd):
    for i in range(len(pd)):
        pd = change_crossing(pd, i)
    return pd


def writhe(pd):
    return sum(-1 if over_enters_at_b(x, 2 * len(pd)) else 1 for x in pd)


def _join(pairs, x, y):
    """Join edge ends x and y in a matching. Returns (matching, closed a loop?)."""
    if x == y:
        return pairs, True
    pairs = dict(pairs)
    px, py = pairs.pop(x, x), pairs.pop(y, y)
    if px == y and py == x:
        return pairs, True
    if px != x:
        del pairs[px]
    if py != y:
        del pairs[py]
    pairs[px], pairs[py] = py, px
    return pairs, False


def jones(pd):
    """Jones polynomial as a sorted tuple of (exponent of t, coefficient)."""
    states = {(): {0: 1}}
    for a, b, c, d in pd:
        new = {}
        for key, poly in states.items():
            for power, joins in ((1, ((a, b), (c, d))), (-1, ((a, d), (b, c)))):
                pairs, loops = dict(key), 0
                for x, y in joins:
                    pairs, closed = _join(pairs, x, y)
                    loops += closed
                out = {e + power: k for e, k in poly.items()}
                for _ in range(loops):
                    step = {}
                    for e, k in out.items():
                        step[e + 2] = step.get(e + 2, 0) - k
                        step[e - 2] = step.get(e - 2, 0) - k
                    out = step
                target = new.setdefault(tuple(sorted(pairs.items())), {})
                for e, k in out.items():
                    target[e] = target.get(e, 0) + k
        states = new
    (key, poly), = states.items()
    assert key == ()
    # Divide by the value of one loop, -A^2 - A^-2, then normalise by writhe.
    poly = {e: k for e, k in poly.items() if k}
    quotient = {}
    while poly:
        top = max(poly)
        k = -poly.pop(top)
        quotient[top - 2] = k
        poly[top - 4] = poly.get(top - 4, 0) + k
        if not poly[top - 4]:
            del poly[top - 4]
    w = writhe(pd)
    sign = -1 if w % 2 else 1
    terms = {}
    for e, k in quotient.items():
        exponent = e - 3 * w
        assert exponent % 4 == 0
        terms[-exponent // 4] = sign * k
    return tuple(sorted(terms.items()))


def fingerprint(pd):
    """Jones polynomial with knot Floer ranks and tau. Tells a knot from its mirror."""
    h = pd_to_hfk([tuple(x) for x in pd])
    return jones(pd), tuple(sorted(h["ranks"].items())), h["tau"]
