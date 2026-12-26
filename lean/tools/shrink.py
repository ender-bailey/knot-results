"""Find smaller diagrams for an unknotting sequence, so that Lean can check it quickly.

Run from the repository root, after building changewalk, movewalk and pairwalk in /tmp:
    python lean/tools/shrink.py results/certificates/sum_5_1_12a_541.json 0 60

The arguments are a certificate, the sequence to use (counting from 0) and the seconds
for each run of changewalk. The script looks for diagrams of up to 22 crossings in which
one crossing change does the job of the first and the second change. pairwalk shrinks the
diagrams in the certificate, and changewalk looks for new ones. It joins them up with
movewalk, and writes the shortest chain to results/certificates/lean_*.json, which
from_diagrams.py turns into a Lean certificate. The walks stop on wall time, so a second
run can give other diagrams. That does not matter, because Lean checks the result.
"""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from certify import change, connected_sum, mirror
from from_diagrams import flat, length, summands
from knotknower.knotinfo import load

LARGEST = 22
KEEP = 2  # from each of pairwalk and changewalk
WORKERS = 4


def run(tool, a, b, seconds, seed):
    """b is a diagram, or for pairwalk the crossing to change in a."""
    b = str(b) if tool == "pairwalk" else flat(b)
    out = subprocess.run([f"/tmp/{tool}", flat(a), b, str(seconds), str(seed)],
                         capture_output=True, text=True).stdout
    return json.loads(out)


def after(stage):
    return change(stage["pd"], [stage["change"]])


def join(a, b):
    """Steps in the shortest path found from a to b, or None. Tries longer walks if short ones fail."""
    found = [f for s in range(1, 9) if (f := run("movewalk", a, b, 3, s))]
    if not found:
        found = [f for s in range(9, 13) if (f := run("movewalk", a, b, 15, s))]
    return min(map(length, found), default=None)


def candidates(pool, start, target, given, seconds):
    kept = []
    for tool, a, b in (("pairwalk", given["pd"], given["change"]), ("changewalk", start, target)):
        runs = pool.map(lambda s: run(tool, a, b, seconds, s), range(1, 5))
        found = [f for f in runs if f and len(f["pd"]) <= LARGEST]
        kept += sorted(found, key=lambda f: len(f["pd"]))[:KEEP]
    return kept


def main(path, index, seconds):
    data = json.loads(Path(path).read_text())["sequences"][index]
    pieces = [[s["name"], -1 if s["mirror_of_knotinfo"] else 1] for s in data["summands"]]
    # KnotInfo stops at 13 crossings. Larger knots keep the diagram in the certificate.
    known = load(13)
    own = {s["name"]: s["pd"] for s in data["summands"] if s["name"] not in known}
    first = connected_sum(*(t if s == 1 else mirror(t)
                            for t, (_, s) in zip(summands(pieces, own), pieces)))
    changes = [dict(pd=c["before"], change=c["change"], after=c["after"]) for c in data["changes"]]
    last = {k: changes[2][k] for k in ("pd", "change")}
    with ThreadPoolExecutor(WORKERS) as pool:
        one = candidates(pool, first, changes[0]["after"], changes[0], seconds)
        two = candidates(pool, changes[0]["after"], changes[1]["after"], changes[1], seconds)
        print("crossings:", *([len(x["pd"]) for x in c] for c in (one, two)), flush=True)
        legs = {(0, i): (first, x["pd"]) for i, x in enumerate(one)}
        legs |= {(1, i, j): (after(x), y["pd"]) for i, x in enumerate(one) for j, y in enumerate(two)}
        legs |= {(2, j): (after(y), last["pd"]) for j, y in enumerate(two)}
        steps = dict(zip(legs, pool.map(lambda ab: join(*ab), legs.values())))
    print(steps)
    chains = [(steps[0, i] + steps[1, i, j] + steps[2, j], i, j)
              for i in range(len(one)) for j in range(len(two))
              if None not in (steps[0, i], steps[1, i, j], steps[2, j])]
    if not chains:
        raise SystemExit("no chain found")
    best, i, j = min(chains)
    name = Path(path).name
    out = Path(path).with_name(name.replace("sum_", "lean_"))
    stages = ",\n".join("  " + json.dumps(s) for s in (one[i], two[j], last))
    out.write_text(f"""{{
 "summands": {json.dumps(pieces)},
 "own": {json.dumps(own)},
 "note": "Smaller diagrams for sequence {index} (counting from 0) in {name}. Signed names as in knotinfo.py; change is a 0-based index into pd.",
 "stages": [
{stages}
 ]
}}
""")
    print(f"{out}: {best} steps before the last change")


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
