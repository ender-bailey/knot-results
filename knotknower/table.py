"""Table of prime knots with at most 15 crossings and their HOMFLY keys.

    python -m knotknower.table        (about 5 minutes on 4 cores; writes to DATA)

A node is a prime knot by name, or a composite with at most 15 crossings. Its key is
a 64-bit hash of the HOMFLY polynomial, the same for a knot and its mirror image.
Needs Regina and the optional package snappy_15_knots.
"""
import hashlib
import os
import pickle
from multiprocessing import Pool
from pathlib import Path

import snappy

from .knotinfo import load
from .published import link
from .search import as_regina, key_of, pd_of

try:
    import snappy_15_knots  # noqa: F401  (extends SnapPy's table)
except ImportError:
    pass

# Working files are large and can be rebuilt, so they stay out of the repository.
DATA = Path(os.environ.get("KNOT_DATA", Path.home() / "knot-data"))
COUNTS = {11: (367, 185), 12: (1288, 888), 13: (4878, 5110), 14: (19536, 27436), 15: (85263, 168030)}


def names():
    yield from load(10)
    for n, (alternating, other) in COUNTS.items():
        yield from (f"K{n}a{i}" for i in range(1, alternating + 1))
        yield from (f"K{n}n{i}" for i in range(1, other + 1))


def hashed(text):
    return int.from_bytes(hashlib.blake2b(text.encode(), digest_size=8).digest(), "big")


def key(diagram):
    return hashed(key_of(diagram))


def entry(name):
    if name[0] == "K":
        pd = pd_of(link("dt", snappy.Manifold(name).DT_code()[0]))
    else:
        pd = [list(x) for x in load(10)[name].pd]
    return name, tuple(map(tuple, pd)), key(as_regina(pd))


def primes():
    """[(name, PD code, key)], built once and saved."""
    path = DATA / "primes.pickle"
    if not path.exists():
        DATA.mkdir(parents=True, exist_ok=True)
        with Pool() as pool:
            rows = pool.map(entry, list(names()), chunksize=500)
        path.write_bytes(pickle.dumps(rows))
    return pickle.loads(path.read_bytes())


if __name__ == "__main__":
    rows = primes()
    print(len(rows), "prime knots,", len({r[2] for r in rows}), "HOMFLY keys")
