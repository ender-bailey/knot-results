"""Crossing changes between all knots with at most 15 crossings.

    python -m knotknower.changes --rounds 0 3        (diagram numbers 0, 1, 2 of every knot)

Diagram 0 of a knot is its tabulated one. The others are inflated at random, with a
seed made from the knot and the number, so any diagram can be made again. Every crossing
of each diagram is changed, and the result simplified and hashed (see table.py).

Rows of an edge file: source number, diagram number, crossing, size after
simplifying, key of the result. An edge names its target only by key. Several knots can share
a key, so `bounds15` names a target properly before relying on it.
"""
import argparse
import random
import time
from functools import lru_cache
from itertools import combinations_with_replacement
from multiprocessing import Pool

import numpy as np
import snappy

from .diagrams import mirror
from .search import _pd_with_crossing, as_regina, inflate, pd_of, regina
from .table import DATA, hashed, key, primes

EDGE = np.dtype([("source", "i4"), ("number", "i2"), ("crossing", "i2"), ("size", "i2"), ("key", "u8")])
LARGEST = 17


def crossings_of(name):
    return int(name.split("_")[0]) if "_" in name else int(name[1:3])


@lru_cache(None)
def nodes():
    """[(name, PD, key)]: primes, then composites with at most 15 crossings.

    A composite is named by its signed summands, such as "7_1 # -7_1", up to mirror image.
    """
    import pickle
    path = DATA / "nodes.pickle"
    if path.exists():
        return pickle.loads(path.read_bytes())
    from .knotinfo import load
    small, known = {}, load(12)
    for name, pd, _ in primes():
        n = crossings_of(name)
        if n <= 12:
            short = name if "_" in name else f"{n}{name[3]}_{name[4:]}"
            small.setdefault(n, []).append((name, known[short]))
    signed = {n: [(name, s) for name, k in ks for s in k.signs] for n, ks in small.items()}
    amphichiral = {name for ks in small.values() for name, k in ks if k.amphichiral}
    pds = {name: k.pd for ks in small.values() for name, k in ks}

    def multisets(total, smallest):
        """Tuples of crossing numbers, in order, adding up to total."""
        if total >= smallest:
            yield (total,)
        for first in range(smallest, total // 2 + 1):
            for rest in multisets(total - first, first):
                yield (first, *rest)

    def choices(sizes):
        if not sizes:
            yield ()
            return
        count = sizes.count(sizes[0])
        for head in combinations_with_replacement(signed[sizes[0]], count):
            for rest in choices(sizes[count:]):
                yield head + rest

    out, seen = list(primes()), set()
    for total in range(6, 16):
        for sizes in multisets(total, 3):
            if len(sizes) == 1:
                continue
            for combo in choices(sizes):
                name = composite_name(combo, amphichiral)
                if name in seen:
                    continue
                seen.add(name)
                links = [snappy.Link([list(x) for x in (pds[a] if s == 1 else mirror(pds[a]))]) for a, s in combo]
                d = links[0]
                for other in links[1:]:
                    d = d.connected_sum(other)
                pd = pd_of(d)
                out.append((name, tuple(map(tuple, pd)), key(as_regina(pd))))
    path.write_bytes(pickle.dumps(out))
    return out


def composite_name(combo, amphichiral):
    fix = lambda sign: tuple(sorted((a, 1 if a in amphichiral else s * sign) for a, s in combo))
    order = lambda c: tuple((crossings_of(a), a, -s) for a, s in c)
    best = min((tuple(sorted(fix(s), key=lambda x: (crossings_of(x[0]), x[0], -x[1]))) for s in (1, -1)), key=order)
    return " # ".join(("-" if s == -1 else "") + a for a, s in best)


def diagram(source, number):
    """Diagram `number` of node `source`, always the same one."""
    d = as_regina(nodes()[source][1])
    if number:
        rng = random.Random(source * 100003 + number)
        inflate(d, rng.randint(10, 60), rng)
    return d


def edges_from(job):
    source, numbers = job
    rows, seen, keys = [], set(), set()
    for number in numbers:
        big = diagram(source, number)
        for i in range(big.size()):
            m = regina.Link(big)
            m.change(m.crossing(i))
            m.simplify()
            if m.size() > LARGEST:
                continue
            sig = m.sig()
            if sig in seen:
                continue
            seen.add(sig)
            k = key(m)
            if (k, m.size() > 15) not in keys:
                keys.add((k, m.size() > 15))
                rows.append((source, number, i, m.size(), k))
    return np.array(rows, EDGE)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--rounds", type=int, nargs=2, default=(0, 1), metavar=("FIRST", "STOP"))
    ap.add_argument("--composites", action="store_true", help="only the composite knots")
    ap.add_argument("--sample", type=int, help="only this many random knots, as a test")
    args = ap.parse_args()
    begin, first = time.time(), len(primes()) if args.composites else 0
    sources = range(first, len(nodes()))
    if args.sample:
        sources = random.Random(0).sample(sources, args.sample)
    numbers = range(*args.rounds)
    with Pool() as pool:
        rows = np.concatenate(pool.map(edges_from, [(s, numbers) for s in sources], chunksize=200))
    label = f"{'composites' if args.composites else 'all'}_{args.rounds[0]}_{args.rounds[1]}"
    np.save(DATA / f"edges_{label}{'_sample' if args.sample else ''}.npy", rows)
    print(f"{len(sources)} knots, {len(rows)} edges, {time.time() - begin:.0f} s")
