"""Build the atlas: is u(A # B) = u(A) + u(B) for each pair of small prime knots?

Run `python -m knotknower.atlas` from the repository root. It writes
results/pairs.csv, results/knots.csv and results/summary.md.

Upper bounds spread along crossing changes. If one crossing change turns A into
A', then u(A # B) <= 1 + u(A' # B). Starting from the re-checked published
sequences, we apply this until nothing improves. The same step read backwards
gives lower bounds: u(A # B) >= u(A' # B) - 1.

Stronger lower bounds are read from results/sum_bounds.csv, which
`python -m knotknower.sumbounds` computes from the basic bounds here. Run that
first if anything in bounds.py, published.py or the crossing changes is new.
More come from results/embedding_bounds.csv (`knotknower.embedbounds`), under names of
their own, because nobody outside the project has reviewed them. "Lattice embedding" is
our extension of Owens' test. "Correction terms, listed forms" is his published
test with our code. The summary counts both.
"""
import csv
from collections import Counter
from pathlib import Path

import numpy as np

from . import published
from .bounds import lower_bound
from .diagrams import change_crossing
from .identify import UNKNOT, identify
from .knotinfo import load

RESULTS = Path(__file__).resolve().parent.parent / "results"
SEARCHES = RESULTS / "searches"
# Sequences used as seeds. 3_1 # 10_6 is also re-checked, but u(10_6) is unknown.
SEEDS = tuple(published.SEQUENCES)
# Has a partner outside this table: 14a7385, by arXiv:2611.29233 (preprint).
PREPRINT_PARTNERS = {"3_1"}
EMBEDDING, LISTED_FORMS = "lattice embedding", "correction terms, listed forms"


def flip(node):
    name, sign = node
    return node if name == UNKNOT[0] or load()[name].amphichiral else (name, -sign)


def crossing_change_graph():
    """Edges between signed knots, from one change in each KnotInfo diagram."""
    edges = set()
    for knot in load().values():
        for i in range(len(knot.pd)):
            other = identify(change_crossing(knot.pd, i))
            if other and other[0] != "sum":
                node = (knot.name, 1)
                for a, b in ((node, other), (flip(node), flip(other))):
                    edges.update(((a, b), (b, a)))
    return edges


def read_sum_bounds(files):
    """[(name1, +1), (name2, sign), lower bound, method]."""
    rows = []
    for name in files:
        with open(RESULTS / name, newline="") as f:
            for r in csv.DictReader(f):
                method = r["methods"]
                if name == "embedding_bounds.csv" and method == "correction terms":
                    method = LISTED_FORMS
                rows.append(((r["knot1"], 1), (r["knot2"], -1 if r["mirror2"] == "yes" else 1),
                             int(r["lower"]), method))
    return rows


def build(extra=("sum_bounds.csv", "embedding_bounds.csv")):
    """All pairs with bounds. extra names the files of stronger bounds to use."""
    knots = load()
    nodes = [UNKNOT] + [(k.name, s) for k in knots.values() for s in k.signs]
    index = {n: i for i, n in enumerate(nodes)}
    n = len(nodes)
    neighbours = [[] for _ in nodes]
    for a, b in sorted(crossing_change_graph()):
        if a != b:
            neighbours[index[a]].append(index[b])

    u_high = np.array([0] + [knots[a].u_high for a, _ in nodes[1:]])
    upper = u_high[:, None] + u_high[None, :]
    lower = np.zeros((n, n), int)
    method = {}
    for i, a in enumerate(nodes):
        for j in range(i, n):
            parts = [(knots[x], s) for x, s in (a, nodes[j]) if x != UNKNOT[0]]
            value, why = lower_bound(*parts) if parts else (0, "")
            if len(parts) == 1:
                value, why = max((value, why), (parts[0][0].u_low, "KnotInfo"))
            lower[i, j] = lower[j, i] = value
            method[i, j] = why

    for name in SEEDS:
        (a, b), total = published.check(name)
        for x, y in ((a, b), (flip(a), flip(b))):
            i, j = index[x], index[y]
            upper[i, j] = upper[j, i] = min(upper[i, j], total)

    for a, b, value, why in read_sum_bounds(extra):
        for x, y in ((a, b), (flip(a), flip(b))):
            i, j = sorted((index[x], index[y]))
            if value > lower[i, j]:
                lower[i, j] = lower[j, i] = value
                method[i, j] = why

    direct = lower.copy()
    while True:
        before = upper.sum() - lower.sum()
        for i, near in enumerate(neighbours):
            if near:
                upper[i] = np.minimum(upper[i], upper[near].min(axis=0) + 1)
                lower[i] = np.maximum(lower[i], lower[near].max(axis=0) - 1)
        upper, lower = np.minimum(upper, upper.T), np.maximum(lower, lower.T)
        if upper.sum() - lower.sum() == before:
            break
    assert (lower <= upper).all(), "contradictory bounds"

    pairs = []
    for i in range(1, n):
        for j in range(i, n):
            a, b = nodes[i], nodes[j]
            if a[1] == -1 and (b[1] == -1 or knots[b[0]].amphichiral):
                continue  # mirror image of a pair already listed
            if a[1] == -1 and a[0] == b[0]:
                continue
            if a[1] == -1:
                continue  # (A-, B+) is the mirror of (A+, B-)
            ka, kb = knots[a[0]], knots[b[0]]
            if ka.amphichiral and b[1] == -1:
                continue
            low, high = int(lower[i, j]), int(upper[i, j])
            total = ka.u_low + kb.u_low
            if not (ka.u_known and kb.u_known):
                status = "summand unknown"
            elif low == total:
                status = "additive"
            elif high < total:
                status = "fails"
            else:
                status = "undecided"
            why = method[i, j] if direct[i, j] == low else "crossing change"
            pairs.append(dict(knot1=ka.name, knot2=kb.name, mirror2="yes" if b[1] == -1 else "no",
                              sum_of_u=total if ka.u_known and kb.u_known else "",
                              lower=low, upper=high, status=status, lower_from=why))
    return pairs, neighbours, nodes


def partners(pairs, neighbours, nodes):
    """name -> how we know the knot has a partner with which additivity fails."""
    knots, found = load(), {}
    for p in pairs:
        if p["status"] == "fails":
            for a, b in ((p["knot1"], p["knot2"]), (p["knot2"], p["knot1"])):
                found.setdefault(a, f"with {b}")
    for name in PREPRINT_PARTNERS:
        found.setdefault(name, "preprint 2611.29233")
    # A partner of A' also works for A if one change A -> A' lowers u by one.
    changed = True
    while changed:
        changed = False
        for i, near in enumerate(neighbours[1:], 1):
            name = nodes[i][0]
            for j in near:
                other = nodes[j][0]
                if (name not in found and other in found and knots[name].u_known
                        and knots[other].u_known and knots[name].u_low == knots[other].u_low + 1):
                    found[name] = f"via {other}"
                    changed = True
    return found


def write(pairs, found):
    RESULTS.mkdir(exist_ok=True)
    knots = load()
    with open(RESULTS / "pairs.csv", "w", newline="") as f:
        w = csv.DictWriter(f, pairs[0], lineterminator="\n")
        w.writeheader()
        w.writerows(pairs)
    with open(RESULTS / "knots.csv", "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["knot", "u", "partner"])
        for k in knots.values():
            u = k.u_low if k.u_known else f"{k.u_low}-{k.u_high}"
            w.writerow([k.name, u, found.get(k.name, "")])
    lines = ["# Atlas summary", "", "Generated by `python -m knotknower.atlas`. Do not edit.", "",
             "| Max crossings | Pairs | Additive | Fails | Undecided |", "|---|---|---|---|---|"]
    for limit in (7, 8, 9, 10):
        c = Counter(p["status"] for p in pairs
                    if max(knots[p["knot1"]].crossings, knots[p["knot2"]].crossings) <= limit)
        total = c["additive"] + c["fails"] + c["undecided"]
        lines.append(f"| {limit} | {total:,} | {c['additive']:,} | {c['fails']:,} | {c['undecided']:,} |")
    lines += ["", "Pairs with a summand whose own u is unknown are in pairs.csv but not counted here.", ""]
    count = lambda method: sum(p["status"] == "additive" and method in p["lower_from"] for p in pairs)
    lines += [f"Of the additive pairs, {count(EMBEDDING):,} rest on our own extension of Owens' test "
              f"(\"{EMBEDDING}\" in pairs.csv) and {count(LISTED_FORMS):,} on our code that lists "
              f"forms for his published test (\"{LISTED_FORMS}\"). An internal review of the method found no "
              "error. Nobody outside the project has checked the code.", ""]
    known = [k for k in knots.values() if k.u_known]
    without = [k for k in known if k.name not in found]
    lines += [f"A failing partner is known for {len(known) - len(without)} of {len(known)} knots. "
              "Knots with none known, by u:", ""]
    for u in sorted({k.u_low for k in without}):
        names = [k.name for k in without if k.u_low == u]
        lines.append(f"- u = {u} ({len(names)}): {', '.join(names)}")
    (RESULTS / "summary.md").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return lines


if __name__ == "__main__":
    pairs, neighbours, nodes = build()
    print("\n".join(write(pairs, partners(pairs, neighbours, nodes))))
