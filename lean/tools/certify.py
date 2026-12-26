"""Write a Lean certificate for a published unknotting sequence.

Run from the repository root:
    g++ -O2 -std=c++17 -o /tmp/movepath lean/tools/movepath.cpp
    python lean/tools/certify.py /tmp/movepath "4_1 # 9_10"
or, when that finds no path, with random walks instead:
    g++ -O2 -std=c++17 -o /tmp/movewalk lean/tools/movewalk.cpp
    python lean/tools/certify.py /tmp/movewalk "7_1 # 7_1"

SnapPy's checks jump between diagrams of the same knot. This script finds the
Reidemeister moves in between, starting from the connected sum of the KnotInfo
diagrams, and writes them to lean/KnotCert/Sum_*.lean. Lean checks the result, so
nothing here has to be trusted. As a second check of the move rules, the Jones
polynomial is compared along every path. Both searches
give the same answer every time, unless they run out of time.
"""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from knotknower.diagrams import jones  # noqa: E402
from knotknower.knotinfo import load  # noqa: E402
from knotknower.published import SEQUENCES, changed, link, summands  # noqa: E402

UNKNOT = ((0, 1),)
PER_FILE = 5  # parts in one Lean file


def change(pd, crossings):
    return [c[1:] + c[:1] if i in crossings else list(c) for i, c in enumerate(pd)]


def mirror(pd):
    return change(pd, range(len(pd)))


def pd_of(kind, code):
    return [list(x) for x in link(kind, code).PD_code(min_strand_index=1)]


def connected_sum(a, b):
    """The same rule as connectedSum in Diagram.lean."""
    shift = max(max(c) for c in a)
    b = [[x + shift for x in c] for c in b]

    def replace_first(pd, old, new):
        i, j = next((i, j) for i, c in enumerate(pd) for j in range(4) if c[j] == old)
        pd = [list(c) for c in pd]
        pd[i][j] = new
        return pd
    return replace_first(a, 1, 1 + shift) + replace_first(b, 1 + shift, 1)


def other_ends(pd):
    ends = {}
    for i, c in enumerate(pd):
        for p, label in enumerate(c):
            ends.setdefault(label, []).append((i, p))
    return {s: t for a, b in ends.values() for s, t in ((a, b), (b, a))}


def oriented(pd):
    """Relabel 1, 2, ... along the knot, as knotknower.diagrams expects."""
    other, slot, label = other_ends(pd), (0, 0), 1
    new, start = [[0] * 4 for _ in pd], [0] * len(pd)
    while True:
        i, p = slot
        new[i][p] = label
        if p % 2 == 0:
            start[i] = p
        label = label % (2 * len(pd)) + 1
        out = (i, (p + 2) % 4)
        new[i][out[1]] = label
        slot = other[out]
        if slot == (0, 0):
            return [c[r:] + c[:r] for c, r in zip(new, start)]


def jones_of(pd):
    # One crossing is always the unknot, and too few edges to read a direction from.
    return jones(oriented(pd)) if len(pd) > 1 else UNKNOT


def relabelling(d, e):
    """For each crossing of e, its position in d and the half turn to read it from."""
    ends_d, ends_e = other_ends(d), other_ends(e)

    def extend(start):
        image, queue = {0: start}, [0]
        while queue:
            k = queue.pop()
            for p in range(4):
                k2, p2 = ends_e[k, p]
                i2, q2 = ends_d[image[k][0], (image[k][1] + p) % 4]
                found = (i2, (q2 - p2) % 4)
                if found[1] % 2 or image.get(k2, found) != found:
                    return None
                if k2 not in image:
                    image[k2] = found
                    queue.append(k2)
        return [image[k] for k in range(len(e))]

    images = (extend((i, r)) for i in range(len(d)) for r in (0, 2))
    return next(w for w in images if w and len({i for i, _ in w}) == len(d))


def layout(pd):
    """Colours, directions, the walk along the knot and the faces (Layout in Lean)."""
    other = other_ends(pd)
    white, runs, walk, slot = {}, {}, [], (0, 0)
    while pd and (not walk or slot != (0, 0)):
        i, p = slot
        if p % 2 == 0:  # colours alternate along the knot
            white[i] = len(walk) % 2 == 0
        runs[i, p % 2] = p < 2
        walk.append(4 * i + p)
        slot = other[i, (p + 2) % 4]
    faces, seen = [], set()
    for start in other:
        face, s = [], start
        while s not in seen:
            seen.add(s)
            face.append(4 * s[0] + s[1])
            s = other[s[0], (s[1] + 1) % 4]
        if face:
            faces.append(face)
    return [(white[i], runs[i, 0], runs[i, 1]) for i in range(len(pd))], walk, faces


def round_face(pd, step):
    """The path keepsTogether asks for, going round a face beyond a two-sided one."""
    if step["k"] != 2:
        return []
    i, r, j, _ = step["a"][:4]
    other, s = other_ends(pd), (i, (r + 3) % 4)
    path = [pd[i][s[1]]]
    while True:
        k, p = other[s]
        if k == i and p == (r + 2) % 4:
            return path[::-1]
        assert k not in (i, j), "the diagram would fall apart"
        s = (k, (p + 1) % 4)
        path.append(pd[k][s[1]])


def lean(value):
    if isinstance(value, bool):
        return str(value).lower()
    if isinstance(value, tuple):
        return "(" + ", ".join(map(lean, value)) + ")"
    if isinstance(value, list):
        return "[" + ", ".join(map(lean, value)) + "]"
    return str(value)


def lean_pd(pd):
    return lean([tuple(c) for c in pd])


def lean_layout(pd):
    return "\u27e8" + ", ".join(map(lean, layout(pd))) + "\u27e9"


def lean_step(before, after, step, up):
    """One move, and the diagram after it. If up, the move leads from after to before."""
    move = f"(.r{step['k']} " + " ".join(map(str, step["a"][:2 * step["k"]])) + ")"
    path = lean(round_face(after if up else before, step))
    if up:
        return f".undo {move} {lean_pd(after)} {lean_layout(after)} {path}", after
    return f".move {move} {lean_layout(after)} {path}", after


def walk(tool, a, b, seeds=range(1, 41), seconds=20):
    """The shortest of several random walks."""
    def one(seed):
        run = subprocess.run([tool, a, b, str(seconds), str(seed)], capture_output=True, text=True)
        return json.loads(run.stdout)
    with ThreadPoolExecutor(4) as pool:
        found = [f for f in pool.map(one, seeds) if f]
    return min(found, key=lambda f: len(f["f"]) + len(f["b"] or []), default=None)


def moves(tool, a, b, extra):
    """Lean steps from a to b, or to the round unknot if b is None."""
    for more in extra:
        limit = max(len(a), len(b or [])) + more
        flat = [" ".join(str(x) for c in d for x in c) if d else "-" for d in (a, b)]
        if tool.endswith("movewalk"):
            found = walk(tool, *flat)
        else:
            run = subprocess.run([tool, *flat, str(limit), "60"], capture_output=True, text=True)
            found = json.loads(run.stdout)
        if found:
            break
    else:
        return None
    return lean_steps(found, a)


def lean_steps(found, a):
    """A path found from a, as Lean steps."""
    ahead, back = found["f"], found["b"] or []
    expected = jones_of(a)
    assert all(jones_of(s["d"]) == expected for s in ahead + back)
    out = [lean_step(x["d"], y["d"], y, y["up"]) for x, y in zip(ahead, ahead[1:])]
    if back:
        d, e = ahead[-1]["d"], back[-1]["d"]
        out.append((f".relabel {lean(relabelling(d, e))} {lean_pd(e)} {lean_layout(e)}", e))
        for x, y in reversed(list(zip(back, back[1:]))):
            out.append(lean_step(y["d"], x["d"], y, not y["up"]))
    return out


def certificate(tool, name):
    stages, knots = SEQUENCES[name], load()
    pieces = summands(link(*stages[0][:2]))
    tables = [[list(c) for c in knots[n].pd] for n, _ in pieces]
    current = connected_sum(*(t if s == 1 else mirror(t) for t, (_, s) in zip(tables, pieces)))
    first = current
    target = pd_of(*stages[0][:2])
    steps = moves(tool, current, target, (0, 1, 2))
    current = target
    for i, (kind, code, crossings) in enumerate(stages):
        # DT codes and PD codes number crossings differently, so match by Jones.
        after = pd_of(kind, changed(code, crossings))
        wanted = {jones_of(after), jones_of(mirror(after)) if after else UNKNOT}
        for chosen in combinations(range(len(current)), len(crossings)):
            new = change(current, chosen)
            if jones_of(new) not in wanted:
                continue
            target = pd_of(*stages[i + 1][:2]) if i + 1 < len(stages) else None
            if target and jones_of(target) != jones_of(new):
                target = mirror(target)
            if target and jones_of(target) != jones_of(new):
                continue
            path = moves(tool, new, target, (0, 1, 2))
            if path is not None:
                for k, c in enumerate(chosen):
                    new = change(current, chosen[:k + 1])
                    steps.append((f".change {c} {lean_layout(new)}", new))
                steps += path
                current = target
                break
        else:
            raise SystemExit(f"{name}: no path found at stage {i}")
    return pieces, tables, first, steps


def in_parts(first, steps, start, count, end, proof, size=12):
    """Lean texts for the steps, in parts of the given size, and a proof from them.

    start and end name the first and last diagrams, or end is None to finish at a
    diagram with no name. proof shows how to go on from the end."""
    texts, uses, here, left = [], [], first, count
    chunks = [steps[i:i + size] for i in range(0, len(steps), size)]
    for i, chunk in enumerate(chunks):
        after = left - sum(s.startswith(".change") for s, _ in chunk)
        stop, text = f"d{i + 1}", ""
        if end and i == len(chunks) - 1:
            stop = end
        else:
            text += f"def {stop} : Diagram := {lean_pd(chunk[-1][1])}\n\n"
        listed = ",\n  ".join(s for s, _ in chunk)
        text += f"""def L{i} : Layout := {lean_layout(here)}

def part{i} : List Step := [
  {listed}]

theorem fits{i} : L{i}.fits {start} = true := by decide +kernel

theorem checked{i} : check {start} L{i} part{i} {left} {stop} {after} = true := by decide +kernel

"""
        texts.append(text)
        uses.append(f"check_sound fits{i} checked{i} <|\n  ")
        start, here, left = stop, chunk[-1][1], after
    return texts, "".join(uses) + proof


def write(pieces, tables, first, steps, source):
    count = sum(s.startswith(".change") for s, _ in steps)
    ident = "_".join(n for n, _ in pieces)
    args = " ".join(f"k{n}" if s == 1 else f"(mirror k{n})" for n, s in pieces)
    shown = " # ".join(n if s == 1 else f"mirror {n}" for n, s in pieces)
    defs = "\n\n".join(f"def k{n} : Diagram := {lean_pd(t)}"
                       for n, t in dict(zip([n for n, _ in pieces], tables)).items())
    parts, proof = in_parts(first, steps, "sum", count, None, ".round 0")
    folder, module = ROOT / "lean" / "KnotCert", f"Sum_{ident}"
    head = f"""/-! {shown}, undone in {count} crossing changes.

Generated by {source} The diagrams of the summands are KnotInfo's. -/

namespace KnotCert.{module}

"""
    start = f"{defs}\n\ndef sum : Diagram := connectedSum {args}\n\n"
    # Lean keeps everything it has checked in memory until a file ends, so long
    # certificates are spread over several files.
    files = [parts[i:i + PER_FILE] for i in range(0, len(parts), PER_FILE)]
    needs = "KnotCert.Basic"
    for i, group in enumerate(files):
        text, name = start + "".join(group), module
        if i < len(files) - 1:
            name = f"{module}_{i + 1}"
        else:
            text += f"theorem unknots : Unknots sum {count} :=\n  {proof}\n\n"
        (folder / f"{name}.lean").write_text(f"import {needs}\n\n{head}{text}end KnotCert.{module}\n")
        needs, start = f"KnotCert.{name}", ""
    print(f"{module}: {shown}, {count} changes, {len(steps) - count} other steps")


if __name__ == "__main__":
    author = ("from our\nown search" if SEQUENCES[sys.argv[2]][0][0] == "pd"
              else "Brittenham and\nHermiller's")
    write(*certificate(sys.argv[1], sys.argv[2]),
          f"`lean/tools/certify.py`. Do not edit. The sequence is {author}.")
