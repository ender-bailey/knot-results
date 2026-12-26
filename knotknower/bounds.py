"""Proved lower bounds for the unknotting number of a connected sum.

1. Let f be tau, s/2 or minus half a Tristram-Levine signature at a generic
   point. Changing a positive crossing to a negative one lowers f by 0 or 1, and
   f(unknot) = 0. So u >= max(0, all f) - min(0, all f). Each f adds under #.
2. u generators present the Alexander module, so H_1 of the n-fold cyclic
   branched cover needs at most (n-1)u generators. Ranks mod p add under #.
3. Scharlemann: a sum of two nontrivial knots has u >= 2.
"""
from math import ceil

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
EPS = 1e-6


def _value(steps, x):
    value = 0
    for position, after in steps:
        if position < x:
            value = after
    return value


def _spread(summands):
    """summands: list of (Knot, sign)."""
    values = [0, sum(e * k.tau for k, e in summands), sum(e * k.s for k, e in summands) / 2]
    cuts = sorted({0.0, 1.0} | {p for k, _ in summands for p, _ in k.steps})
    for left, right in zip(cuts, cuts[1:]):
        if right - left > EPS:
            middle = (left + right) / 2
            values.append(-sum(e * _value(k.steps, middle) for k, e in summands) / 2)
    return ceil(max(values) - min(values) - EPS)


def _module_rank(summands):
    best = 0
    tables = [dict(k.torsion) for k, _ in summands]
    for n in set.intersection(*map(set, tables)):
        for p in PRIMES:
            rank = sum(t % p == 0 for table in tables for t in table[n])
            best = max(best, ceil(rank / (n - 1)))
    return best


def lower_bound(*summands):
    """Returns (bound, name of the method that gave it)."""
    options = [(_spread(summands), "signature/tau/s"), (_module_rank(summands), "branched covers")]
    if len(summands) > 1:
        options.append((2, "Scharlemann"))
    return max(options, key=lambda x: x[0])
