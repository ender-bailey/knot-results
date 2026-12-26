"""Check that u(K # P_m) <= 3 for a whole family P_m, one knot for every integer m.

    python -m knotknower.family results/certificates/family_5_1_8_2.json

A certificate has three stages. Each is a diagram with one crossing to change and one
crossing x that stands for a row of m crossings, so it describes a knot for each m:

    stage 1: the sum K # P_m.   Changing the crossing gives M_m.
    stage 2: again M_m.         Changing the crossing gives N_m.
    stage 3: again N_m.         Changing the crossing gives the unknot.

To compare two stages for every m at once, put a circle C around the row. A twist
by two crossings is 1/n surgery on C, so m = 0 and m = 1 with their circles
cover the even and the odd m. SnapPy looks for an isometry of the two link exteriors
that takes meridians to meridians and longitudes to longitudes. Such an isometry survives every
surgery, so the knots agree for every m. In the last stage, knot and circle must
come apart, which makes every knot of the family trivial.

The even and the odd m may need different routes. Then stages 2 and 3 give a link of knot and circle
for each parity instead: {"links": [[PD labels, crossing to change] for m = 0, the same for m = 1]}.

The isometry is an exact match of triangulations. It is not a floating point estimate.
"""
import argparse
import json
import random
from pathlib import Path

import snappy
from spherogram import Crossing, Link

from .goeritz import signatures
from .search import as_regina, key_of, pd_of
from .twist import halves, twisted


def with_circle(pd, x, axis, m):
    """The diagram with crossing x replaced by m = -1, 0 or 1 crossings and a circle around the row.

    The circle is the last four crossings. Other crossings keep their order. Labels only say
    which ends are joined.
    """
    sw, se, ne, nw = pd[x][axis:] + pd[x][:axis]  # as in twist.twisted
    rest = [list(c) for i, c in enumerate(pd) if i != x]
    low, high = sw, nw
    if m:
        row = [low, "low", "high", high]
        under = axis if m > 0 else 1 - axis
        rest.append(row if under == 0 else row[1:] + row[:1])
        low, high = "low", "high"
    # The front of the circle runs over both strands, the back runs under both.
    return rest + [[high, "front", "high2", "top"], [low, "bottom", "low2", "front"],
                   ["back", ne, "top", "high2"], ["bottom", se, "back", "low2"]]


def build(labels):
    ends = {}
    for i, x in enumerate(labels):
        for corner, label in enumerate(x):
            ends.setdefault(label, []).append((i, corner))
    crossings = [Crossing(str(i)) for i in range(len(labels))]
    for (i, a), (j, b) in ends.values():
        crossings[i][a] = crossings[j][b]
    return Link(crossings)


def circle(diagram, size):
    """Number of the component made of the last four crossings only."""
    last = {str(i) for i in range(size - 4, size)}
    for k, component in enumerate(diagram.link_components):
        if {end.crossing.label for end in component} == last and len(component) == 4:
            return k
    raise ValueError("the circle is not a component of its own")


def circle_beside(diagram, i):
    """Number of the circle in a link of two components, given a crossing of the knot with itself."""
    ends = [k for k, component in enumerate(diagram.link_components)
            for end in component if end.crossing.label == str(i)]
    if len(diagram.link_components) != 2 or len(ends) != 2 or ends[0] != ends[1]:
        raise AssertionError("the changed crossing is not one of the knot with itself")
    return 1 - ends[0]


def change(labels, i):
    return [x[1:] + x[:1] if k == i else x for k, x in enumerate(labels)]


def same_link(one, i, two, j):
    """Is there an isometry of the exteriors that respects the circles and the framings?

    i and j are crossings where the knot meets itself.
    """
    links = build(one), build(two)
    return same_exterior(links[0], circle_beside(links[0], i), links[1], circle_beside(links[1], j))


def same_exterior(link, k, other, l, tries=30):
    """The same for two links of a knot and a circle, where the circles are components k and l."""
    a, b = link.exterior(), other.exterior()
    for _ in range(tries):
        try:
            # +-identity on both cusps also means that orientation is kept.
            return any(f.cusp_images()[k] == l and all(
                abs(m[0, 0]) == 1 and m[0, 0] == m[1, 1] and m[0, 1] == m[1, 0] == 0 for m in f.cusp_maps())
                for f in a.is_isometric_to(b, return_isometries=True))
        except RuntimeError:
            a.randomize()
            b.randomize()
    return False


def is_sum(labels, fixed, partner, tries=60):
    """Is this link the sum of the fixed knot with the knot of `partner`, circle included?

    The fixed knot is compared by Regina's signature of its smallest diagram, which tells mirror images apart.
    """
    want = as_regina(fixed).sig(False)  # False: mirror images get different signatures
    diagram = build(labels)
    for _ in range(tries):
        diagram.simplify("global")
        pieces = diagram.deconnect_sum()
        if len(pieces) == 2 and sorted(len(p.link_components) for p in pieces) == [1, 2]:
            knot, link = sorted(pieces, key=lambda p: len(p.link_components))
            if as_regina(pd_of(knot)).sig(False) == want:
                # The circle is the component that never crosses itself. The partner always does.
                plain = [k for k, c in enumerate(link.link_components) if len({e.crossing for e in c}) == len(c)]
                other = build(partner)
                return len(plain) == 1 and same_exterior(link, plain[0], other, circle(other, len(partner)))
        diagram = build(labels)
        diagram.backtrack(20)
    return False


def comes_apart(labels, tries=60):
    """Do the knot and the circle become two separate round circles?"""
    diagram = build(labels)
    for _ in range(tries):
        diagram.simplify("global")
        if not diagram.crossings:
            return diagram.unlinked_unknot_components == 2
        diagram.backtrack(20)
    return False


def stage(entry, m):
    """(labels with circle, index of the crossing to change). The row has m + offset crossings."""
    if "links" in entry:
        return entry["links"][m]
    x, i = entry["twist"], entry.get("change", 0)
    return with_circle(entry["pd"], x, entry["axis"], m + entry.get("offset", 0)), i if i < x else i - 1


def check(certificate):
    """Raises if a stage fails. Returns the number of crossing changes."""
    stages, partner = certificate["stages"], certificate["partner"]
    for m in (0, 1):
        # The first stage is the sum of the fixed knot and the partner with the same circle.
        assert is_sum(stage(stages[0], m)[0], certificate["fixed_pd"], stage(partner, m)[0]), f"not the sum, parity {m}"
        for one, two in zip(stages, stages[1:]):
            labels, i = stage(one, m)
            assert same_link(change(labels, i), i, *stage(two, m)), f"stages differ for parity {m}"
        labels, i = stage(stages[-1], m)
        circle_beside(build(labels), i)
        assert comes_apart(change(labels, i)), f"the last knot is not trivial for parity {m}"
    # `is_sum` compares the partner by its exterior, which can miss a mirror image. Signatures of members do not.
    if "pd" in partner:
        for m in (-3, -2, 2, 3):
            code = twisted(partner["pd"], partner["twist"], m, partner["axis"])
            parts = member(certificate, m) if code else None
            if parts:
                assert signatures(parts[1], [()])[0] == signatures(code, [()])[0], f"the partner is a mirror image, m = {m}"
    return len(stages)


def member(certificate, m):
    """The two summands of the sum with number m, as PD codes, the fixed knot first."""
    first = certificate["stages"][0]
    parts = halves(as_regina(twisted(first["pd"], first["twist"], m, first["axis"])), random.Random(m), 20)
    if parts is None:
        return None
    fixed = key_of(as_regina(certificate["fixed_pd"]))
    return sorted(parts, key=lambda p: key_of(as_regina(p)) != fixed)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("certificate", type=Path)
    ap.add_argument("--members", type=int, default=4, help="also describe the sums with |m| up to this")
    args = ap.parse_args()
    data = json.loads(args.certificate.read_text())
    print(data["claim"])
    print("crossing changes, for every m:", check(data))
    for m in range(-args.members, args.members + 1):
        parts = member(data, m)
        if parts is None:
            print(m, "sum not visible, try again")
            continue
        fixed, partner = parts
        print(f"m = {m}: signatures {int(signatures(fixed, [()])[0])} and {int(signatures(partner, [()])[0])},",
              "partner", ", ".join(x.name() for x in snappy.Link(partner).exterior().identify()[:3]) or "(not in SnapPy's tables)")
