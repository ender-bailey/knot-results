"""Find routes for lean/tools/spot.py: moves that never touch the free spot.

Run from the repository root (about 10 minutes on 4 cores for each family):
    g++ -O2 -march=native -o /tmp/boxwalk lean/tools/boxwalk.cpp
    python lean/tools/spotroute.py family_3_1_10_6
    python lean/tools/spotroute.py family_4_1_9_10

A number at the end multiplies the time limits, for a family where some stretch is not found. (family_4_1_13a1295 needed about 4.)

results/certificates/family_*.json has a diagram with a crossing change for each of the three stages. This looks for
better diagrams of the first two stages, for the best edge at which to join the two knots, and for short paths between
the stages, and writes results/certificates/lean_family_*.json. The search is random and stops by the clock, so another
run gives another route. Lean checks the result.
"""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

from certify import ROOT
from family import changed, Mine, replace_first

FOLDER = ROOT / "results" / "certificates"


def front(pd, i):
    return [pd[i]] + pd[:i] + pd[i + 1:]


def change(pd, i):
    return changed(Mine(pd, ()), i).R


def load(name):
    data = json.loads((FOLDER / f"{name}.json").read_text())
    box, axis = data["partner"]["twist"], data["partner"]["axis"]
    partner, fixed = front(data["partner"]["pd"], box), data["fixed_pd"]
    s = max(x for c in fixed for x in c)
    sums = {e: replace_first(e + s, 1, [[x + s for x in c] for c in partner]) + replace_first(1, e + s, fixed)
            for e in sorted({x for c in partner for x in c})}
    stages = []
    for t in data["stages"]:
        assert t["axis"] == axis
        stages.append((front(t["pd"], t["twist"]), t["change"] + (t["change"] < t["twist"])))
    return partner, axis, sums, stages


def boxwalk(mode, a, b, axis, seconds, seed):
    flat = [" ".join(str(x) for c in d for x in c) or "-" for d in (a, b)]
    out = subprocess.run(["/tmp/boxwalk", mode, *flat, str(axis), str(seconds), str(seed), "sealed"],
                         capture_output=True, text=True).stdout
    return json.loads(out) if out.strip() else None


def length(path):
    return len(path["f"]) + len(path["b"] or [])


def search(name, effort=1):
    partner, axis, sums, stages = load(name)
    with ThreadPoolExecutor(4) as pool:
        # diagrams for the first two changes, nearer to the next stage
        found = [[dict(pd=d, change=c)] for d, c in stages[:2]]
        jobs = [(k, seed) for k in (0, 1) for seed in range(1, 7)]
        for (k, _), r in zip(jobs, pool.map(lambda j: boxwalk("change", stages[j[0]][0], stages[j[0] + 1][0], axis, 45 * effort, j[1]), jobs)):
            if r:
                found[k].append(r)
        first, second = found
        ends = {("start", e, i): (d, x["pd"]) for e, d in sums.items() for i, x in enumerate(first)}
        ends |= {("middle", i, k): (change(x["pd"], x["change"]), y["pd"]) for i, x in enumerate(first) for k, y in enumerate(second)}
        ends |= {("late", k): (change(y["pd"], y["change"]), stages[2][0]) for k, y in enumerate(second)}
        paths = {n: p for n, p in zip(ends, pool.map(lambda n: boxwalk("path", *ends[n], axis, 12 if n[0] == "start" else 12 * effort, 1), ends)) if p}

        print(name, "found", {kind: sum(n[0] == kind for n in paths) for kind in ("start", "middle", "late")}, "of", len(ends), flush=True)

        def best(count):
            whole = []
            for e in sums:
                for i in range(len(first)):
                    for k in range(len(second)):
                        need = [("start", e, i), ("middle", i, k), ("late", k)]
                        if all(n in paths for n in need):
                            whole.append((sum(length(paths[n]) for n in need), need))
            return sorted(whole)[:count]

        jobs = [(n, seed) for n in dict.fromkeys(n for _, need in best(8) for n in need) for seed in range(2, 8)]
        for (n, _), p in zip(jobs, pool.map(lambda j: boxwalk("path", *ends[j[0]], axis, 20 * effort, j[1]), jobs)):
            if p and length(p) < length(paths[n]):
                paths[n] = p
        last = [p for p in pool.map(lambda seed: boxwalk("path", change(*stages[2]), [], axis, 10 * effort, seed), range(1, 9)) if p]
    total, need = best(1)[0]
    (_, e, i), (_, _, k), _ = need
    last = min(last, key=length)
    legs = [dict(path=paths[n], pd=x["pd"], changes=[x["change"]]) for n, x in
            zip(need, (first[i], second[k], dict(pd=stages[2][0], change=stages[2][1])))]
    route = dict(axis=axis, partner=partner, label=e, start=sums[e], legs=[*legs, dict(path=last)])
    (FOLDER / f"lean_{name}.json").write_text(json.dumps(route) + "\n")
    print(name, "about", total + length(last), "steps")


if __name__ == "__main__":
    names = [a for a in sys.argv[1:] if not a.isdigit()]
    for which in names:
        search(which, *(int(a) for a in sys.argv[1:] if a.isdigit()))
