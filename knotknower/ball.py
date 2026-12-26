"""Show that the free spot of a family can hold any tangle, not only a row of twists.

    python -m knotknower.ball results/certificates/family_5_1_8_2.json

A certificate of `family.py` lists diagrams with a crossing x that stands for a row of twists. Let B be
a ball around x, and K(X) the knot with the tangle X in B. The claim checked here, for every tangle X:

    (first knot)(X)  ->  M(X)  ->  N(X)  ->  the closure D(X) that undoes a row of twists

SnapPy compares the diagrams for one tangle only, the outside of a crossing of 11a_266. That is
enough because the double cover of this tangle has more volume than the covers of the
outsides can hold, so a map between the knots has to carry the ball along. The proof is in
docs/families.md, "Any tangle in the free spot".
"""
import argparse
import json
from pathlib import Path

import regina
import snappy
from spherogram import Crossing, IntegerTangle, Link, RationalTangle, Tangle
from spherogram.links.tangles import join_strands

from . import family
from .family import build, change, circle, stage
from .knotinfo import load
from .search import as_regina, key_of

FILLER = "11a_266"
TETRAHEDRON = 1.0149417  # no hyperbolic tetrahedron has more volume


def join(crossings, corners, tangle=None):
    """Objects for spherogram, with equal labels joined.

    crossings: lists of 4 labels. corners: the four labels sw, se, nw, ne where a tangle meets
    the rest. With `tangle` its ends go there. Without it, return (objects, the four ends).
    """
    objects, ends = [Crossing(str(i)) for i in range(len(crossings))], {}
    for c, labels in zip(objects, crossings):
        for k, label in enumerate(labels):
            ends.setdefault(label, []).append((c, k))
    if tangle is not None:
        for k, label in enumerate(corners):
            ends.setdefault(label, []).append(tangle.adjacent[k])
    for places in ends.values():
        if len(places) == 2:
            join_strands(*places)
    if tangle is not None:
        return objects
    return objects, [ends[label][0] for label in corners]


def filler(turned=False, behind=False):
    """The outside of crossing 0 of 11a_266, as a tangle.

    turned: by 180 degrees in the plane. behind: seen from the other side of the plane.
    """
    first, *rest = [list(x) for x in load(13)[FILLER].pd]
    around = [first[i] for i in (0, 3, 2, 1)]  # counterclockwise for the tangle on the outside
    if behind:
        rest, around = [x[::-1] for x in rest], around[::-1]
    around = around[1:] + around[:1]  # this quarter turn gives a knot in the known families
    if turned:
        around = around[2:] + around[:2]
    sw, se, ne, nw = around
    objects, ends = join(rest, (sw, se, nw, ne))
    return Tangle(2, objects, ends)


def put(entry, tangle, changed=False):
    """The diagram of a certificate entry with `tangle` in the free spot, its crossing changed or not."""
    pd, x, axis = entry["pd"], entry["twist"], entry["axis"]
    sw, se, ne, nw = pd[x][axis:] + pd[x][:axis]  # as in twist.twisted
    rest = [c for i, c in enumerate(change(pd, entry["change"]) if changed else pd) if i != x]
    tangle = tangle.copy()
    return Link(join(rest, (sw, se, nw, ne), tangle) + tangle.crossings)


def row(m):
    """A row of m crossings, with the sign used in twist.twisted."""
    return IntegerTangle(-m)


def three_arms(a):
    """A tangle that is not rational, made of the twists -1/a and 1/(a + 1). Its closure D is the unknot."""
    return -((RationalTangle(-1, a) + RationalTangle(1, a + 1)).invert())


def ring():
    """Two strands side by side and a circle around both, as a tangle. Added to a row it circles the row."""
    objects, ends = join([["nw", "front", "ne", "top"], ["sw", "bottom", "se", "front"],
                          ["back", "NE", "top", "ne"], ["bottom", "SE", "back", "se"]],
                         ("sw", "SE", "nw", "NE"))
    return Tangle(2, objects, ends)


def closure(tangle):
    """D(X): the ends on the left are joined, and the ends on the right. It undoes a row of twists."""
    tangle = tangle.copy()
    join_strands(tangle.adjacent[0], tangle.adjacent[2])
    join_strands(tangle.adjacent[1], tangle.adjacent[3])
    return Link(tangle.crossings)


def simplified(link):
    link = link.copy()
    link.simplify("global")
    return link


def matches(first, second, tries=20):
    """SnapPy finds an isometry that keeps the meridian and the longitude of a hyperbolic knot, up to
    reversing both. So the knots are the same, and not mirror images."""
    m, n = first.exterior(), second.exterior()
    for _ in range(tries):
        try:
            found = m.is_isometric_to(n, return_isometries=True)
        except RuntimeError:
            found = []
        if any(f.cusp_maps()[0].list() in ([1, 0, 0, 1], [-1, 0, 0, -1]) for f in found):
            return True
        m.randomize()
        n.randomize()
    return False


def covers(entry, m, changed=False):
    """Candidates for the double cover of the outside of the ball, branched along its two strands.

    Take the link of knot and circle, and its double cover branched along the knot. The circle lifts to
    two curves, each parallel to the core of the cover of the ball, which is a solid torus. Drilling one
    of them out leaves the double cover of the outside. If the knot has determinant 1, homology can't tell
    the lift of the knot from those of the circle, and all three candidates are returned.
    """
    labels, i = stage(entry, m)
    link = build(change(labels, i) if changed else labels)
    c = circle(link, len(labels))
    knot = link.sublink([1 - c]).exterior()
    knot.dehn_fill((2, 0), 0)
    closed, = knot.covers(2)
    closed.dehn_fill((1, 0), 0)
    exterior = link.exterior()
    exterior.dehn_fill((2, 0), 1 - c)
    exterior.dehn_fill((1, 0), c)
    double, = exterior.covers(2)  # one, since the knot group has one map onto Z/2
    drilled = []
    for k in range(double.num_cusps()):
        part = double.copy()
        part.dehn_fill((0, 0), k)
        drilled.append(smallest(part))
    # The lift of the knot is the cusp whose removal only adds a Z to the homology of the closed cover.
    torsion = [sorted(d.homology().elementary_divisors()) for d in drilled]
    expected = sorted([0] + closed.homology().elementary_divisors())
    lifts = [d for d, t in zip(drilled, torsion) if t != expected]
    if expected == [0] and all(t == [0] for t in torsion):
        lifts = drilled
    elif len(drilled) != 3 or len(lifts) != 2:
        raise AssertionError("could not tell the lifts of knot and circle apart")
    return sorted(lifts, key=lambda d: d.num_tetrahedra())


def smallest(manifold, tries=60):
    """The filled triangulation with the fewest tetrahedra in a few random tries."""
    best = None
    for _ in range(tries):
        new = manifold.filled_triangulation()
        new.simplify()
        if best is None or new.num_tetrahedra() < best.num_tetrahedra():
            best = new
    return best


def filler_cover():
    """The double cover of the filler: the outside of crossing 0 of 11a_266."""
    pd = [list(x) for x in load(13)[FILLER].pd]
    double = covers(dict(pd=pd, twist=0, axis=0), 1)[0]
    for _ in range(100):
        if double.solution_type() == "all tetrahedra positively oriented":
            return double
        double.randomize()
    raise AssertionError("no hyperbolic structure found")


def is_free_product(manifold, order, tries=50):
    """True if SnapPy presents the group as Z * Z/order."""
    for _ in range(tries):
        group = manifold.fundamental_group()
        relators = group.relators()
        if len(group.generators()) == 2 and len(relators) == 1 and relators[0].lower() in (
                g * order for g in group.generators()):
            return True
        manifold.randomize()
    return False


def is_solid_torus(manifold, tries=50):
    """True if SnapPy presents the group as Z. An irreducible manifold with one torus as boundary is then
    a solid torus."""
    for _ in range(tries):
        group = manifold.fundamental_group()
        if len(group.generators()) == 1 and not group.relators():
            return True
        manifold.randomize()
    return False


def is_irreducible(manifold, tries=20):
    """True if some triangulation shows that no sphere splits the manifold.

    A sphere that does not bound a ball could be made normal (Kneser). Every normal surface is a positive sum of
    vertex surfaces, and Euler characteristics add up. So if no vertex surface has a positive one, no normal
    surface is a sphere. All vertices must be ideal, since a sphere surrounds an ordinary vertex.
    """
    manifold = manifold.filled_triangulation()
    for _ in range(tries):
        triangulation = regina.Triangulation3(manifold._to_string())
        assert triangulation.isValid() and triangulation.isOrientable()
        if all(v.isIdeal() for v in triangulation.vertices()):
            surfaces = regina.NormalSurfaces(triangulation, regina.NS_STANDARD)
            if all(s.eulerChar() <= 0 for s in surfaces):
                return True
        manifold.randomize()
    return False


def is_not_solid_torus(manifold):
    """True if some cover of degree up to 5 has homology other than Z. A solid torus has none."""
    return any(c.homology().elementary_divisors() != [0] for d in range(2, 6) for c in manifold.covers(d))


def check(certificate):
    """Raise AssertionError unless the three changes work for every tangle. Return a short report."""
    first, *_ = stages = certificate["stages"]
    if any("links" in e for e in stages):
        raise ValueError("needs one diagram per stage with a crossing for the free spot")
    # Every row of twists ends at the unknot. This also fixes which trivial tangle is left outside at the end.
    family.check(certificate)
    double, report = filler_cover(), {}
    symmetries = [f.cusp_maps()[0].list() for f in double.is_isometric_to(double, return_isometries=True)]
    assert all(f in ([1, 0, 0, 1], [-1, 0, 0, -1]) for f in symmetries), "the filler has too much symmetry"
    report["volume of the filler"] = round(float(double.volume()), 3)

    now = put(first, row(first.get("offset", 0)) + filler(), changed=True)
    assert len(now.link_components) == 1, "the filler does not give a knot"
    now, report["outsides"], report["filler turned to"] = simplified(now), [], []
    for entry in stages[1:]:
        for turned, behind, left in ((t, b, l) for b in (False, True) for t in (False, True) for l in (True, False)):
            spot = filler(turned, behind)
            twists = row(entry.get("offset", 0))
            spot = twists + spot if left else spot + twists
            other = simplified(put(entry, spot))
            if key_of(as_regina(pd_code(other))) == key_of(as_regina(pd_code(now))) and matches(now, other):
                break
        else:
            raise AssertionError("two stages differ with the filler")
        report["filler turned to"].append((turned, behind, left))
        now = simplified(put(entry, spot, changed=True))
        outside, _ = covers(entry, 0)
        # Gromov: the hyperbolic pieces of a manifold have at most this volume per tetrahedron.
        assert outside.num_tetrahedra() * TETRAHEDRON < float(double.volume()) - 0.1, "the outside is too large"
        assert is_irreducible(outside), "the outside may split off a summand"
        assert is_not_solid_torus(outside), "the outside is trivial"
        report["outsides"].append(outside.num_tetrahedra())
    assert all(map(is_solid_torus, covers(stages[-1], 0, changed=True))), "the last outside is not trivial"
    fixed = abs(determinant(certificate["fixed_pd"]))
    assert is_free_product(covers(first, 0)[0], fixed), "the first outside does not split"
    return report


def pd_code(link):
    return [list(x) for x in link.PD_code(min_strand_index=1)]


def determinant(pd):
    knot = snappy.Link(pd).exterior()
    knot.dehn_fill((2, 0), 0)
    double, = knot.covers(2)
    double.dehn_fill((1, 0), 0)
    return double.homology().order()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    data = json.loads(parser.parse_args().certificate.read_text())
    print(data["claim"])
    print("The same three changes work with any tangle in the free spot:", check(data))
