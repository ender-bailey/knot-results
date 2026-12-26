"""Name a knot diagram with at most 10 crossings, including which mirror image it is.

Such a knot is the unknot, a prime knot from the table, or a sum of smaller
ones. We return a name only when the fingerprint fits exactly one of those.
"""
from functools import lru_cache
from itertools import combinations_with_replacement

import snappy

from .diagrams import fingerprint, mirror
from .knotinfo import load

UNKNOT = ("0_1", 1)


def _product(f, g):
    jones, ranks = {}, {}
    for source1, source2, out in ((f[0], g[0], jones), (f[1], g[1], ranks)):
        for e1, k1 in source1:
            for e2, k2 in source2:
                e = (e1[0] + e2[0], e1[1] + e2[1]) if isinstance(e1, tuple) else e1 + e2
                out[e] = out.get(e, 0) + k1 * k2
    clean = lambda d: tuple(sorted((e, k) for e, k in d.items() if k))
    return clean(jones), clean(ranks), f[2] + g[2]


@lru_cache(None)
def _table():
    prime = {}
    for k in load(10).values():
        for sign in k.signs:
            prime[k.name, sign] = fingerprint(k.pd if sign == 1 else mirror(k.pd))
    table = {(((0, 1),), (((0, 0), 1),), 0): [UNKNOT]}
    for node, f in prime.items():
        table.setdefault(f, []).append(node)
    small = [n for n in prime if load(10)[n[0]].crossings <= 7]
    for size in (2, 3):
        for combo in combinations_with_replacement(small, size):
            if sum(load(10)[n].crossings for n, _ in combo) <= 10:
                f = prime[combo[0]]
                for node in combo[1:]:
                    f = _product(f, prime[node])
                table.setdefault(f, []).append(("sum",) + combo)
    return table


def _exterior(pd):
    return snappy.Link([list(x) for x in pd]).exterior()


def identify(pd):
    """(name, sign), a ("sum", ...) tuple, or None if the answer is ambiguous."""
    if len(pd) > 10:
        return None
    if len(pd) < 3:
        return UNKNOT
    found = _table().get(fingerprint(pd), [])
    if len(found) > 1 and len({n[0] for n in found}) == len(found) and "sum" not in {n[0] for n in found}:
        exterior, matches = _exterior(pd), []
        for node in found:
            try:
                if exterior.is_isometric_to(_exterior(load(10)[node[0]].pd)):
                    matches.append(node)
            except RuntimeError:
                pass
        found = matches
    return found[0] if len(found) == 1 else None
