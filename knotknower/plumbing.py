"""Lower bound 3 for a whole family of two-bridge knots K(An + B, .), by a finite list of lattice embeddings.

The proof is in docs/families.md, "Proof that L_n needs 3 changes". In short: if K has signature 4 and u(K) = 2, then
the double branched cover S bounds a positive definite W of rank 4 with vectors x1, x2, f1, f2, where xi.xj = 2 or 0 and
fi.xj = 1 or 0 (Owens). -S bounds the chain G = (2, ..., 2, a, b, ...) with n - 1 leading twos. By Donaldson G + W embeds in the
standard lattice. For large n the twos fill n coordinates and the other vectors of G do not use them, except the first one, which uses one.
So all embeddings are found in the remaining coordinates, once for every n.

    python -m knotknower.plumbing 46 21      (partners L_n of 4_1)
    python -m knotknower.plumbing 76 33      (published partners K_n of 4_1)
"""
import argparse
from itertools import combinations, product


def chain(p, q):
    """[a, b, ...] with p/q = a - 1/(b - 1/...): a plumbing whose boundary is a lens space of order p."""
    out = []
    while q:
        a = -(-p // q)
        out.append(a)
        p, q = q, a * q - p
    return out


def spin_term(entries):
    """Rank minus the square of the Wu class: the signature, up to sign, of the two-bridge knot."""
    n, square = len(entries), lambda w: sum(a * x for a, x in zip(entries, w)) + 2 * sum(x * y for x, y in zip(w, w[1:]))
    for w in product((0, 1), repeat=n):
        near = (0,) + w + (0,)
        if all((a * w[i] + near[i] + near[i + 2] - a) % 2 == 0 for i, a in enumerate(entries)):
            return n - square(w)


def tail(a, b, odd=False):
    """(first entry after the twos less 1, the other entries) for det an + b, the same for every n. -S bounds that chain.

    For even n, or for odd n: the signature depends on the parity.
    """
    found = set()
    for n in (7, 9, 11) if odd else (6, 8, 10):
        entries = chain(a * n + b, a * n + b - a)
        if entries[:n - 1] != [2] * (n - 1) or entries[n - 1] < 3 or spin_term(entries) != -4:
            raise ValueError("needs signature 4 and a chain that starts with n - 1 twos")
        found.add(tuple(entries[n - 1:]))
    (first, *rest), = found
    return [first - 1, *rest]


def vectors(size, norm):
    if size == 0:
        return [()] if norm == 0 else []
    out, a = [], 0
    while a * a <= norm:
        out += [(s,) + rest for rest in vectors(size - 1, norm - a * a) for s in {a, -a}]
        a += 1
    return out


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def embeddings(entries, joined, size):
    """All vectors in Z^size with these squares, product -1 where `joined` (each with the one before) and 0 otherwise.

    Up to permutations and signs of the coordinates.
    """
    found = [()]
    for k, norm in enumerate(entries):
        new, choices = {}, vectors(size, norm)
        for old in found:
            for v in choices:
                if all(dot(v, w) == (-1 if j == k - 1 and joined[k] else 0) for j, w in enumerate(old)):
                    columns = zip(*old, v)
                    new.setdefault(tuple(sorted(max(c, tuple(-x for x in c)) for c in columns)), old + (v,))
        found = list(new.values())
    return found


def room(entries, extra=()):
    """For each embedding, the number of ways to place x1 and x2. All zero: 2 changes are ruled out for every n from `start`.

    `extra` is a second chain, for a sum with another knot of signature 0. x1 and x2 are vectors a +- b in the complement. They can't
    share a coordinate: then x1.f = x2.f mod 2 for every f, against f1.x1 = 1 and f1.x2 = 0.
    """
    size = len(entries) + len(extra) + 3  # the rank is n - 1 + len(entries) + len(extra) + 4, and the twos take n coordinates
    joined = [True] * len(entries) + [False] + [True] * (len(extra) - 1) if extra else [True] * len(entries)
    out = []
    for vs in embeddings([*entries, *extra], joined, size):
        roots = [y for y in vectors(size, 2) if not any(dot(y, v) for v in vs)]
        out.append(sum(not any(a * b for a, b in zip(x, y)) for x, y in combinations(roots, 2)))
    return out


def start(entries, extra=()):
    """The first n from which the twos can't share coordinates with the other vectors."""
    return max(6, entries[0] + 3, *(e + 1 for e in entries[1:]), *(e + 1 for e in extra))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--odd", action="store_true", help="for odd n")
    args = parser.parse_args()
    entries, kind = tail(args.a, args.b, args.odd), "odd" if args.odd else "even"
    print("after the twos:", [entries[0] + 1, *entries[1:]])
    print("places for x1 and x2, for each embedding:", room(entries), f"for every {kind} n from", start(entries))
    print("the same for the sum with 4_1:", room(entries, (2, 3)), f"for every {kind} n from", start(entries, (2, 3)))
