"""Write a Lean certificate for an unknotting sequence given as PD codes.

Run from the repository root, after building movepath and movewalk:
    python lean/tools/from_diagrams.py results/certificates/lean_3_1_12a_763.json

The file lists the summands and, for each change, a diagram and the crossing to
change in it. This script finds the Reidemeister moves from the sum of the KnotInfo
diagrams to the first diagram, from each changed diagram to the next, and from the
last to the round unknot. It keeps the shortest path found by movepath (up to two
extra crossings) or movewalk (seeds 1 to 60, or longer walks if those fail).
"""
import json
import subprocess
import sys

from certify import change, connected_sum, lean_layout, lean_steps, mirror, walk, write
from knotknower.knotinfo import load


def flat(pd):
    return " ".join(str(x) for c in pd for x in c) if pd else "-"


def length(found):
    return len(found["f"]) + len(found["b"] or [])


def leg(a, b, tools="/tmp"):
    limit = str(max(len(a), len(b)) + 2)
    run = subprocess.run([f"{tools}/movepath", flat(a), flat(b), limit, "60"],
                         capture_output=True, text=True)
    found = [json.loads(run.stdout), walk(f"{tools}/movewalk", flat(a), flat(b), range(1, 61), 5)]
    found = [f for f in found if f] or [
        f for f in [walk(f"{tools}/movewalk", flat(a), flat(b), range(1, 25), 40)] if f]
    if not found:
        raise SystemExit("no path found")
    return lean_steps(min(found, key=length), a)


def summands(pieces, own):
    """The diagrams in KnotInfo's table, or those given for knots that are not in it."""
    knots = load(13)
    return [[list(c) for c in (own[n] if n in own else knots[n].pd)] for n, _ in pieces]


def main(path):
    with open(path) as f:
        data = json.load(f)
    pieces = [tuple(p) for p in data["summands"]]
    tables = summands(pieces, data.get("own", {}))
    first = here = connected_sum(*(t if s == 1 else mirror(t)
                                   for t, (_, s) in zip(tables, pieces)))
    steps = []
    for stage in data["stages"]:
        steps += leg(here, stage["pd"])
        here = change(stage["pd"], [stage["change"]])
        steps.append((f".change {stage['change']} {lean_layout(here)}", here))
    source = f"`lean/tools/from_diagrams.py`. Do not edit. The sequence is from\n`{path}`."
    write(pieces, tables, first, steps + leg(here, []), source)


if __name__ == "__main__":
    main(sys.argv[1])
