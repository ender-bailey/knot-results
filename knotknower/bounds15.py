"""Upper bounds for u of every knot with at most 15 crossings.

    python -m knotknower.bounds15

Starts from KnotInfo's upper bounds (up to 13 crossings), the sums of those for
composites, and the edges made by `changes`: one crossing change alters u by at most
one. Knots are settled in order of their bound. An edge whose key fits several knots
is only used after SnapPy has named the exact target, so each bound rests on named knots.
`via` holds the edge that gave each bound, from which `path` rebuilds the sequence.
"""
import csv
import gzip
import io
import json
import pickle
import time
from collections import Counter
from multiprocessing import Pool

import numpy as np
import snappy

from .atlas import RESULTS
from .changes import composite_name, crossings_of, diagram, nodes
from .identify import identify
from .knotinfo import load, unknotting_ranges
from .published import is_unknot
from .search import knotinfo_name, pd_of, regina
from .table import DATA, key, primes

UNKNOWN = 99
# SnapPy's name -> KnotInfo's, where the two tables number the same knot differently.
RENAMED = {"10_86": "10_83", "10_83": "10_86", "10_163": "10_162", "10_164": "10_163",
           "10_165": "10_164", "10_166": "10_165"}
SAVED = DATA / "bounds15.pickle"


def unknot_key():
    d = regina.Link.fromPD([(4, 2, 5, 1), (8, 6, 1, 5), (6, 3, 7, 4), (2, 7, 3, 8)])
    d.change(d.crossing(0))
    d.simplify()
    assert d.size() == 0
    return key(d)


def table_name(name):
    """KnotInfo's name of a node. Ours are KnotInfo's already up to 10 crossings."""
    return knotinfo_name(name) if name[0] == "K" else name


def starting_bounds():
    ranges, out = unknotting_ranges(), []
    single = lambda name: ranges.get(table_name(name), (0, UNKNOWN))[1]
    for name, *_ in nodes():
        out.append(min(UNKNOWN, sum(single(part.lstrip("-")) for part in name.split(" # "))))
    return np.array(out + [0], "i2")  # the last node is the unknot


def result(source, number, crossing):
    """PD code before and after one crossing change; the second is simplified."""
    d = diagram(source, number)
    before = [list(x) for x in d.pdData()]
    d.change(d.crossing(crossing))
    d.simplify()
    return before, [list(x) for x in d.pdData()]


def name_of(pd):
    """The node name of a knot from its diagram, or None if we cannot tell."""
    if len(pd) < 3:
        return "0_1"
    d = snappy.Link([list(x) for x in pd])
    pieces = d.deconnect_sum()
    if len(pieces) > 1:
        signed = []
        for p in pieces:
            p.simplify("level")
            signed.append(identify(pd_of(p)))
        if None in signed or any(x[0] in ("sum", "0_1") for x in signed):
            return None
        return composite_name(signed, {k.name for k in load().values() if k.amphichiral})
    if len(pd) <= 10:
        small = identify(pd)  # also names torus knots, which have no hyperbolic exterior
        if small and small[0] in load(10):
            return small[0]
    m = d.exterior()
    for _ in range(5):
        try:
            for found in m.identify():
                name = found.name()
                if name in RENAMED or name in load(10):
                    return RENAMED.get(name, name)
                if name[0] == "K" and name[1:3].isdigit() and int(name[1:3]) > 10:
                    return name
        except RuntimeError:
            pass
        m.randomize()
    return "0_1" if is_unknot(d) else None  # some unknot diagrams resist Regina


def _resolve(edge):
    return name_of(result(*edge)[1])


def solve(files, save=True, log=print):
    edges = np.unique(np.concatenate([np.load(f) for f in files]))
    keys = np.array([n[2] for n in nodes()] + [unknot_key()], "u8")
    index = {n[0]: i for i, n in enumerate(nodes())} | {"0_1": len(nodes())}
    bound = starting_bounds()
    via = np.full(len(bound), -1, "i8")
    # Pair each edge with every node that has its key.
    order = np.argsort(keys)
    left = np.searchsorted(keys[order], edges["key"], "left")
    many = np.searchsorted(keys[order], edges["key"], "right") - left
    edge = np.repeat(np.arange(len(edges)), many)
    offset = np.arange(len(edge)) - np.repeat(np.cumsum(many) - many, many)
    target = order[left[edge] + offset]
    source = edges["source"][edge]
    exact = (many[edge] == 1) & (edges["size"][edge] <= 15)
    alive = np.ones(len(edge), bool)
    log(f"{len(edges)} edges, {len(edge)} edge-target pairs, {exact.sum()} exact")
    resolved, cache = 0, {}
    path = DATA / "resolved.pickle"
    if path.exists():
        cache = pickle.loads(path.read_bytes())
    # Up to 15 crossings the table is complete, so a key that fits several knots still
    # gives a bound: the largest among them.
    small = edges["size"][edge] <= 15
    row = lambda e: tuple(int(edges[e][c]) for c in ("source", "number", "crossing"))
    named = np.full(len(edges), -2, "i8")
    with Pool() as pool:
        for level in range(1, 12):
            tried = 0
            while True:
                worst = np.zeros(len(edges), "i2")
                np.maximum.at(worst, edge[alive], bound[target[alive]])
                # Pairs that would bring a knot from above `level` down to it.
                gain = np.full(len(edge), -1, "i8")
                down = alive & (bound[target] == level - 1) & (bound[source] > level)
                up = alive & (bound[source] == level - 1) & (bound[target] > level)
                gain[down], gain[up] = source[down], target[up]
                sure = np.flatnonzero((gain >= 0) & (exact | (down & small & (worst[edge] == level - 1))))
                if len(sure):
                    bound[gain[sure]] = level
                    via[gain[sure]] = edge[sure]
                    continue
                maybe = np.flatnonzero(gain >= 0)
                if not len(maybe):
                    break
                # One try per knot that could gain, then look again.
                pick = maybe[np.unique(gain[maybe], return_index=True)[1]]
                wanted = np.unique(edge[pick])[:8000]
                todo = [row(e) for e in wanted if row(e) not in cache]
                cache.update(zip(todo, pool.map(_resolve, todo, chunksize=20)))
                resolved += len(todo)
                tried += 1
                for e in wanted:
                    named[e] = index.get(cache[row(e)], -1)
                alive[(named[edge] > -2) & (named[edge] != target)] = False
                exact[(named[edge] > -2) & (named[edge] == target)] = True
                if save and todo:
                    path.write_bytes(pickle.dumps(cache))
                if tried % 5 == 0:
                    log(f"  level {level}: {len(pick)} knots could still gain, {resolved} targets named", flush=True)
            log(f"u <= {level}: {np.sum(bound == level)} knots, {resolved} targets named so far", flush=True)
    used = {int(e): tuple(int(edges[e][c]) for c in ("source", "number", "crossing")) for e in via[via >= 0]}
    via = [used.get(int(e)) for e in via]
    if save:
        SAVED.write_bytes(pickle.dumps((bound, via)))
    return bound, via


def report(bound):
    ranges, names = unknotting_ranges(), [n[0] for n in nodes()]
    start = starting_bounds()
    for i, name in enumerate(names):
        parts = name.split(" # ")
        if len(parts) == 1:
            low = ranges.get(table_name(name), (0, 0))[0]
            assert bound[i] >= low, f"{name}: bound {bound[i]} is below KnotInfo's {low}"
        if bound[i] < start[i] < UNKNOWN:
            print("BELOW THE START", name, int(start[i]), "->", int(bound[i]))
    for n in range(11, 16):
        print(n, "crossings:", dict(sorted(Counter(int(b) for b, name in zip(bound, names)
                                                   if "#" not in name and crossings_of(name) == n).items())))


def export(bound, via):
    """Write the primes to results/bounds15.csv.gz.

    A blank source means KnotInfo's own bound. "tighten" means a sequence in tighten.jsonl.
    """
    names = [n[0] for n in nodes()]
    better = {}
    path = RESULTS / "searches" / "tighten.jsonl"
    for line in path.read_text().splitlines() if path.exists() else ():
        r = json.loads(line)
        if r["steps"]:
            better[r["knot"]] = min(r["proved_at_most"], better.get(r["knot"], UNKNOWN))
    with gzip.GzipFile(RESULTS / "bounds15.csv.gz", "wb", mtime=0) as raw, io.TextIOWrapper(raw, newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["knot", "u_at_most", "source", "diagram", "crossing"])
        for name, b, v in zip(names[:len(primes())], bound, via):
            if better.get(name, UNKNOWN) < b:
                out.writerow([name, better[name], "tighten", "", ""])
                continue
            out.writerow([name, int(b), *((names[v[0]], *v[1:]) if v else ("", "", ""))])


if __name__ == "__main__":
    begin = time.time()
    bound, via = solve(sorted(f for f in DATA.glob("edges_*.npy") if "sample" not in f.name))
    report(bound)
    export(bound, via)
    print(f"{time.time() - begin:.0f} s")
