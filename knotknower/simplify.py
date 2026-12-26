"""Simplify a PD code, keeping the knot and its chirality.

Uses Regina when it is installed (`pip install regina`, Linux and Mac only). It
is hundreds of times faster than SnapPy, which we fall back to.
"""
import snappy

try:
    import regina
except ImportError:
    regina = None


def reduced(pd):
    if regina:
        diagram = regina.Link.fromPD([tuple(x) for x in pd])
        diagram.simplify()
        return [list(x) for x in diagram.pdData()]
    diagram = snappy.Link([list(x) for x in pd])
    diagram.simplify("level")
    return [list(x) for x in diagram.PD_code(min_strand_index=1)]


def signature(pd):
    """The same value for the same diagram, however it is written down."""
    if regina:
        return regina.Link.fromPD([tuple(x) for x in pd]).sig()
    n = 2 * len(pd)
    return min(tuple(sorted(tuple((e - 1 + k) % n for e in x) for x in pd)) for k in range(n))
