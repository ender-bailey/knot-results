"""Write one Lean certificate for a whole family of sums.

Run from the repository root:
    python lean/tools/family.py P
    python lean/tools/family.py Q

results/certificates/lean_family_*.json give paths found by boxwalk. In every diagram on them the first crossing is a box that
stands for a row of crossings of any length, and no move but the last touches it. This script
repeats the moves on a template, which is the diagram with a gap in place of the box, and writes
them to lean/KnotCert/FamilyP*.lean or FamilyQ*.lean. Lean finds the layouts and checks everything, so nothing
here has to be trusted.
"""
import json
import sys
from copy import deepcopy

from certify import ROOT, layout, lean, lean_pd
from lower_bound import conditions, correction, evidence, orthogonal, painted

FREE = 60  # labels from here on are for the edges inside the row
PER_FILE = 14
FAMILIES = {
    # entries after the first, kind of the crossing beside the row and its side, route
    "P": ([-1, -1, -1, -4, -1, -2], True, "right", "lean_family_5_1_8_2"),
    "Q": ([2, 1, 2, 1, 2, 1, 2], False, "left", "lean_family_5_1_9_20"),
}


def openmove(R, k, a):
    """The same as openMove in Lean: the crossings after the move, and how edges are renamed."""
    def rot(c, r):
        return list(c[r:]) + list(c[:r])

    if k == 1:
        i, r = a[:2]
        x, x2, p, q = rot(R[i], r)
        assert x == x2 and p != q
        f = lambda e: p if e == q else e
        gone = {i}
    elif k == 2:
        i, r, j, s = a[:4]
        (x, y, p, q), (y2, x2, q2, p2) = rot(R[i], r), rot(R[j], s)
        assert x == x2 and y == y2 and r % 2 != s % 2 and p != p2 and i != j
        g = lambda e: p if e == p2 else e
        assert g(q) != g(q2)
        f = lambda e: g(q) if g(e) == g(q2) else g(e)
        gone = {i, j}
    else:
        i, r, j, s, k3, t = a
        (x, y, xa, ya), (y2, z, yb, zb), (z2, x2, zc, xc) = rot(R[i], r), rot(R[j], s), rot(R[k3], t)
        assert x == x2 and y == y2 and z == z2 and len({i, j, k3}) == 3 and len({r % 2, s % 2, t % 2}) == 2
        new = [list(c) for c in R]
        new[i], new[j], new[k3] = (rot(c, (4 - q) % 4) for c, q in
                                   (([xc, yb, x, y], r), ([ya, zc, y, z], s), ([zb, xa, z, x], t)))
        return new, lambda e: e
    return [[f(e) for e in c] for i, c in enumerate(R) if i not in gone], f


def other_ends(pd):
    ends = {}
    for i, c in enumerate(pd):
        for p, label in enumerate(c):
            ends.setdefault(label, []).append((i, p))
    assert all(len(e) == 2 for e in ends.values())
    return {s: t for a, b in ends.values() for s, t in ((a, b), (b, a))}


class Mine:
    """A template: crossings R and the ends (l, h, r, t) of the gap."""

    def __init__(self, R, ends):
        self.R, self.ends = [list(c) for c in R], tuple(ends)

    def closed(self, axis):
        l, h, r, t = self.ends
        box = [0] * 4
        for i, e in enumerate((l, r, t, h)):  # sw, se, ne, nw
            box[(axis + i) % 4] = e
        return self.R + [box]

    def lean(self):
        return ("⟨[" + ", ".join("(" + ", ".join(map(str, c)) + ")" for c in self.R) + "], "
                + ", ".join(map(str, self.ends)) + "⟩")


def match(tool, mine, axis):
    """For each crossing of the tool's diagram, its place in mine and how far it is turned."""
    d, e = other_ends(tool), other_ends(mine.closed(axis))
    n = len(mine.R)
    assert len(tool) == n + 1
    for off in (0, 2):
        image, queue, good = {0: (n, off)}, [0], True
        while queue and good:
            i = queue.pop()
            for p in range(4):
                j, q = d[i, p]
                j2, q2 = e[image[i][0], (p + image[i][1]) % 4]
                new = (j2, (q2 - q) % 4)
                if new[1] % 2 or image.get(j, new) != new:
                    good = False
                    break
                if j not in image:
                    image[j] = new
                    queue.append(j)
        if good and len(image) == n + 1:
            return image
    raise ValueError("the diagrams differ")


def moved(step, image):
    k, a = step["k"], step["a"]
    out = []
    for i in range(k):
        place, off = image[a[2 * i]]
        out += [place, (a[2 * i + 1] + off) % 4]
    return out


def show(k, a):
    return f"(.r{k} " + " ".join(map(str, a)) + ")"


def follow(mine, path, axis, back=False):
    """The Lean steps along a path of the tool, from its first diagram, or from its last if back."""
    steps = []
    pairs = list(zip(path, path[1:]))
    for x, y in reversed(pairs) if back else pairs:
        here, there = (y["d"], x["d"]) if back else (x["d"], y["d"])
        up = bool(y["up"]) != back  # then the move leads from there to here
        image = match(here, mine, axis)
        if not up:
            a = moved(y, image)
            R, f = openmove(mine.R, y["k"], a)
            mine = Mine(R, map(f, mine.ends))
            steps.append((f".move {show(y['k'], a)}", mine))
            continue
        # Build the diagram there, so that the move leads exactly to mine.
        left, f = openmove(there, y["k"], y["a"])
        relabelling(left, here)  # they may differ in labels only
        gone = set(y["a"][:2 * y["k"]:2]) if y["k"] < 3 else set()
        kept = [i for i in range(len(there)) if i not in gone]
        name, closed = {}, mine.closed(axis)
        for c, new in enumerate(left):
            for p, z in enumerate(new):
                name[z] = closed[image[c][0]][(p + image[c][1]) % 4]
        used, fresh = set(name.values()), iter(range(1, 10 ** 6))
        labels = {z: name[z] for z in {z for c in there for z in c} if f(z) == z and z in name}
        for z in sorted({z for c in there for z in c} - set(labels)):
            labels[z] = next(n for n in fresh if n not in used)
        R = [None] * len(mine.R)
        place = {i: image[c] for c, i in enumerate(kept)}
        for i in range(len(there)):
            named = [labels[z] for z in there[i]]
            if i not in place:
                place[i] = (len(R), 0)
                R.append(named)
                continue
            j, off = place[i]
            named = [named[(p - off) % 4] for p in range(4)]
            if i == 0:
                assert j == len(mine.R)
                ends = [named[(axis + q) % 4] for q in range(4)]
            else:
                R[j] = named
        # the box was matched as the last crossing, so later crossings move down by one
        a = []
        new_at = len(mine.R)
        for i in range(y["k"]):
            c, r = y["a"][2 * i], y["a"][2 * i + 1]
            j, off = place[c]
            a += [j, (r + off) % 4]
        before, mine = mine, Mine(R, (ends[0], ends[3], ends[1], ends[2]))
        R2, f2 = openmove(mine.R, y["k"], a)
        assert R2 == before.R and tuple(map(f2, mine.ends)) == before.ends, (R2, before.R)
        steps.append((f".undo {show(y['k'], a)} {mine.lean()}", mine))
    return mine, steps


def changed(mine, i):
    R = [list(c) for c in mine.R]
    R[i] = R[i][1:] + R[i][:1]
    return Mine(R, mine.ends)


def chain(route, mine):
    """Lean steps for a route, from the template mine to one without crossings."""
    route = deepcopy(route)
    axis, steps = route["axis"], []
    match(route["start"], mine, axis)

    def along(path):
        nonlocal mine, steps
        mine, new = follow(mine, path["f"], axis)
        steps += new
        if path["b"]:
            mine, new = follow(mine, path["b"], axis, back=True)
            steps += new

    for leg in route["legs"][:-1]:
        along(leg["path"])
        for c in leg["changes"]:
            mine = changed(mine, match(leg["pd"], mine, axis)[c][0])
            # the numbering of the tool's diagram stays, so change it there too
            leg["pd"] = [x[1:] + x[:1] if i == c else x for i, x in enumerate(leg["pd"])]
            steps.append((f".change {match(leg['pd'], mine, axis)[c][0]}", mine))
    last = route["legs"][-1]["path"]["f"]
    kink = next(i for i, x in enumerate(last) if i and x["k"] == 1 and x["a"][0] == 0)
    along({"f": last[:kink], "b": None})
    l, h, r, t = mine.ends
    assert not mine.R and l == h and r == t
    return steps


# Starting diagrams, as in Conway.lean

K5_1 = [[2, 8, 3, 7], [4, 10, 5, 9], [6, 2, 7, 1], [8, 4, 9, 3], [10, 6, 1, 5]]


def col(u, sw, se, ne, nw):
    return [sw, se, ne, nw] if u else [se, ne, nw, sw]


def tangle(bs, side):
    if not bs:
        return [], ((1, 2, 2, 1) if side else (1, 1, 2, 2)), 3
    R, (sw, se, ne, nw), n = tangle(bs[1:], not side)
    for _ in range(abs(bs[0])):
        if side:
            R.append(col(bs[0] > 0, se, n, n + 1, ne))
            se, ne = n, n + 1
        else:
            R.append(col(bs[0] > 0, n, n + 1, se, sw))
            sw, se = n, n + 1
        n += 2
    return R, (sw, se, ne, nw), n


def gap(bs):
    R, (sw, se, ne, nw), n = tangle(bs, False)
    return Mine(R, (se, ne, sw, nw)), n


def replace_first(old, new, R):
    R = [list(c) for c in R]
    c = next(c for c in R if old in c)
    c[c.index(old)] = new
    return R


def summed(d, T):
    s = max(x for c in d for x in c)
    return Mine(replace_first(1, 1 + s, d) + replace_first(1 + s, 1, [[x + s for x in c] for c in T.R]),
                [x + s for x in T.ends])


def fill(T, u, ls):
    l, h, r, t = T.ends
    R = [list(c) for c in T.R]
    for a, b in [*ls, (r, t)]:
        R.append(col(u, l, a, b, h))
        l, h = a, b
    return R


def shut(T):
    """The diagram with nothing in the gap."""
    l, h, r, t = T.ends
    return [[r if x == l else t if x == h else x for x in c] for c in T.R]


def relabelling(d, e):
    """For each crossing of e, its number in d and how far it is turned."""
    x, y = other_ends(d), other_ends(e)
    for first in range(len(d)):
        for off in (0, 2):
            image, queue, good = {0: (first, off)}, [0], True  # from e to d
            while queue and good:
                i = queue.pop()
                for p in range(4):
                    j, q = y[i, p]
                    j2, q2 = x[image[i][0], (p + image[i][1]) % 4]
                    new = (j2, (q2 - q) % 4)
                    if new[1] % 2 or image.get(j, new) != new:
                        good = False
                        break
                    if j not in image:
                        image[j] = new
                        queue.append(j)
            if good and len(image) == len(e) == len(d):
                return [image[i] for i in range(len(e))]
    raise ValueError("the diagrams differ")


class Single:
    """Lean steps (Plainstep) for one diagram, following a template whose gap is shut."""

    def __init__(self, d):
        self.d, self.steps = d, []

    def to(self, e):
        if self.d != e:
            self.steps.append(f".relabel {lean(relabelling(self.d, e))} {lean_pd(e)}")
            self.d = e

    def move(self, k, a):
        # the last crossings can leave a round curve, which has no label
        self.d = openmove(self.d, k, a)[0] if len(self.d) > min(k, 2) else []
        self.steps.append(f".move {show(k, a)}")

    def undo(self, k, a, e):
        self.to(openmove(e, k, a)[0])
        self.steps.append(f".undo {show(k, a)} {lean_pd(e)}")
        self.d = e

    def change(self, i):
        self.d = [c[1:] + c[:1] if j == i else c for j, c in enumerate(self.d)]
        self.steps.append(f".change {i}")


def by_signature(T, free):
    """What Temp.needs asks for, for the two shortest rows of type true."""
    out = []
    for ls in ([], [(free, free + 1)]):
        d = fill(T, True, ls)
        bits, walk, faces = layout(d)
        best = []
        for flip in (False, True):
            new = painted(bits, flip)
            if all(w and o == p for w, o, p in new[len(T.R):]):
                vectors, (pairs, paths) = orthogonal(d, new, 1), conditions(d, new, 1)
                m = (len(vectors) - len(pairs) - correction(new) + 1) // 2
                best.append((m, (new, walk, faces), vectors, pairs, paths))
        m, parts, vectors, pairs, paths = max(best, key=lambda x: x[0])
        print("lower bound", m)
        shape = "⟨" + ", ".join(map(lean, parts)) + "⟩"
        out.append(f"(L := {shape}) (vs := {lean(vectors)}) (ks := {lean(pairs)}) (paths := {lean(paths)})")
    return out


HEAD = """/-! Generated by `lean/tools/family.py`. Do not edit. -/

namespace KnotCert.Family{name}

"""


def write(name):
    bs, kind, side, file = FAMILIES[name]
    route = json.loads((ROOT / "results" / "certificates" / f"{file}.json").read_text())
    G, free = gap(bs)
    S = summed(K5_1, G)
    M = 1 + max(x for c in S.R for x in c)
    (l, h, r, t), p, q = S.ends, M, M + 1
    if side == "left":
        T = Mine([col(kind, l, p, q, h)] + S.R, (p, q, r, t))
        thick = Mine([col(not kind, p, M + 2, M + 3, q)] + T.R, (M + 2, M + 3, r, t))
    else:
        T = Mine([col(kind, p, r, t, q)] + S.R, (l, h, p, q))
        thick = Mine([col(not kind, M + 2, p, q, M + 3)] + T.R, (l, h, M + 2, M + 3))
    steps = chain(route, T)
    out = ROOT / "lean" / "KnotCert"
    for old in out.glob(f"Family{name}[0-9]*.lean"):
        old.unlink()

    # templates, and one theorem for each group of steps
    count, here, parts = 3, T, []
    for i in range(0, len(steps), PER_FILE):
        group = steps[i:i + PER_FILE]
        there, left = group[-1][1], count - sum(s.startswith(".change") for s, _ in group)
        parts.append((here, count, there, left, [s for s, _ in group]))
        here, count = there, left
    assert count == 0
    # a row of one crossing of the kind of its neighbour, which then has nothing in the gap
    one = Single(fill(S, kind, []))
    first = one.d
    one.to(shut(T))
    ones, begun, left = [], first, 3
    for i, (s, there) in enumerate(steps):
        what, _, rest = s.partition(" ")
        if what == ".change":
            one.change(int(rest))
        else:
            move = rest[1:rest.index(")")].split()
            k, a = int(move[0][2]), list(map(int, move[1:]))
            one.move(k, a) if what == ".move" else one.undo(k, a, shut(there))
        if i % PER_FILE == PER_FILE - 1 or i == len(steps) - 1:
            now = left - sum(x.startswith(".change") for x in one.steps)
            ones.append((begun, left, one.d, now, one.steps))
            begun, left, one.steps = one.d, now, []
    assert one.d == []
    for i, (a, n, b, k, group) in enumerate(parts):
        lines = ",\n    ".join(group)
        proof = "\n".join(f"  · exact Temp.leads_sound (M := {FREE}) (ls0 := {ls0}) (c := steps{i})\n"
                          f"      (by decide +kernel) {new} h ({same} h') hf" for _ in "ab" for ls0, new, same in
                          (("[]", "⟨List.nodup_nil, by simp [flat]⟩", "same_even"),
                           (f"[({FREE}, {FREE + 1})]", "(pair_new _)", "same_odd")))
        d, n1, e, k1, single = ones[i]
        single = ",\n    ".join(single)
        text = "import KnotCert.Single\n\n" + HEAD.format(name=name) + f"""def steps{i} : List Short := [
    {lines}]

theorem part{i} {{u : Bool}} {{ls : List Pair}} (h : NewPairs {FREE} ls)
    (hf : Unknots (Temp.fill {b.lean()} u ls) {k}) :
    Unknots (Temp.fill {a.lean()} u ls) {n} := by
  cases u <;> rcases Nat.mod_two_eq_zero_or_one ls.length with h' | h'
{proof}

def single{i} : List Plainstep := [
    {single}]

theorem one{i} (hf : Unknots {lean_pd(e)} {k1}) :
    Unknots {lean_pd(d)} {n1} :=
  undoes_sound (c := single{i}) (by decide +kernel) (by decide +kernel) hf

end KnotCert.Family{name}
"""
        (out / f"Family{name}{i}.lean").write_text(text)

    # an empty row, which grows into two crossings that cancel
    a = undone(fill(thick, not kind, []), fill(S, not kind, []))
    none = Single(shut(S))
    pair = fill(T, not kind, [])
    b = undone(pair, shut(S), last=len(pair) - 1)
    none.undo(2, b, pair)
    F = steps[-1][1]
    uses = "\n".join(f"import KnotCert.Family{name}{i}" for i in range(len(parts)))
    nest = "<| ".join(f"part{i} h " for i in range(len(parts)))
    single = "<| ".join(f"one{i} " for i in range(len(parts)))
    lower = by_signature(G, free)
    text = uses + "\n\n" + HEAD.format(name=name) + f"""/-- The sum with the row left out. -/
def bare : Temp := {S.lean()}

/-- `bare` with one crossing of type `{lean(kind)}` beside the gap. -/
def start : Temp := {T.lean()}

/-- `start` with one crossing of the other type, which cancels it, between it and the gap. -/
def thick : Temp := {thick.lean()}

theorem all_rows {{u : Bool}} {{ls : List Pair}} (h : NewPairs {FREE} ls) : Unknots (start.fill u ls) 3 :=
  {nest}<| by
    cases u
    · exact unrow (M := {FREE}) (p0 := ({FREE}, {FREE + 1})) (by decide +kernel) (by decide +kernel) (by decide) (pair_new _) h
    · exact unrow (M := {FREE}) (p0 := ({FREE}, {FREE + 1})) (by decide +kernel) (by decide +kernel) (by decide) (pair_new _) h

/-- A row of crossings of the other type. -/
theorem to_thick {{ls : List Pair}} (h : NewPairs {FREE} ls) (hf : Unknots (thick.fill {lean(not kind)} ls) 3) :
    Unknots (bare.fill {lean(not kind)} ls) 3 := by
  rcases Nat.mod_two_eq_zero_or_one ls.length with h' | h'
  · exact Temp.leads_sound (M := {FREE}) (ls0 := []) (c := [.undo {show(2, a)} thick])
      (by decide +kernel) ⟨List.nodup_nil, by simp [flat]⟩ h (same_even h') hf
  · exact Temp.leads_sound (M := {FREE}) (ls0 := [({FREE}, {FREE + 1})]) (c := [.undo {show(2, a)} thick])
      (by decide +kernel) (pair_new _) h (same_odd h') hf

theorem one : Unknots (bare.fill {lean(kind)} []) 3 :=
  {single}<| .round 0

theorem none : Unknots bare.close 3 :=
  undoes_sound (c := [
    """ + ",\n    ".join(none.steps) + f"""]) (f := start.fill {lean(not kind)} []) (k := 3)
    (by decide +kernel) (by decide +kernel) (all_rows ⟨List.nodup_nil, by simp [flat]⟩)

/-- The partner with the row left out. -/
def partner : Temp := {G.lean()}

theorem needs_rows {{ls : List Pair}} (h : NewPairs {free} ls) {{n : Nat}} (hn : Unknots (partner.fill true ls) n) : 2 ≤ n := by
  rcases Nat.mod_two_eq_zero_or_one ls.length with h' | h'
  · exact Temp.needs (M := {free}) (ls0 := []) {lower[0]}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨List.nodup_nil, by simp [flat]⟩ h (same_even h') hn
  · exact Temp.needs (M := {free}) (ls0 := [({free}, {free + 1})]) {lower[1]}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (pair_new _) h (same_odd h') hn
"""
    if name == "Q":
        m, shape, e, vectors, pairs, paths = evidence(shut(G))
        assert m == 2
        shape = "⟨" + ", ".join(map(lean, shape)) + "⟩"
        text += f"""
theorem needs_none {{n : Nat}} (hn : Unknots partner.close n) : 2 ≤ n :=
  needs_of_bounds (L := {shape}) (e := {e}) (vs := {lean(vectors)}) (ks := {lean(pairs)}) (paths := {lean(paths)})
    (by decide) (by decide +kernel) hn
"""
    (out / f"Family{name}.lean").write_text(text + f"\nend KnotCert.Family{name}\n")
    print(name, len(steps), "steps in", len(parts), "files")


def undone(big, small, last=1):
    """A move of kind 2 with crossings last and 0 that leads from big to small, up to labels."""
    for r in range(4):
        for s in range(4):
            try:
                R, _ = openmove(big, 2, [last, r, 0, s])
                relabelling(R, small)
            except (AssertionError, ValueError):
                continue
            return [last, r, 0, s]
    raise ValueError("no such move")


if __name__ == "__main__":
    for which in sys.argv[1:]:
        write(which)
