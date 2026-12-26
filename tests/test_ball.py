"""The families with any tangle in the free spot. Takes about a minute."""
import copy
import json
import unittest

from spherogram import Tangle

from knotknower.atlas import RESULTS
from knotknower.ball import (check, closure, covers, determinant, filler, is_irreducible, join, matches, pd_code,
                             put, ring, row, simplified, three_arms)
from knotknower.goeritz import signatures
from knotknower.knotinfo import load
from knotknower.published import is_unknot
from knotknower.search import as_regina, key_of
from knotknower.twist import twisted

CERTIFICATES = RESULTS / "certificates"
SECOND = json.loads((CERTIFICATES / "family_5_1_9_20_one_route.json").read_text())
TREFOIL = json.loads((CERTIFICATES / "family_3_1_10_6.json").read_text())  # published, arXiv:2611.29233
FAMILY = json.loads((CERTIFICATES / "family_5_1_8_2.json").read_text())


class Ball(unittest.TestCase):
    def test_rows_agree_with_twisted(self):
        for entry in FAMILY["stages"]:
            for m in (-2, -1, 1, 2, 3):
                pd = twisted(entry["pd"], entry["twist"], m, entry["axis"])
                self.assertEqual(key_of(as_regina(pd_code(simplified(put(entry, row(m)))))), key_of(as_regina(pd)))

    def test_filler_is_the_outside_of_a_crossing(self):
        """Closing it with the right crossing gives 11a_266 back."""
        pd = [list(x) for x in load(13)["11a_266"].pd]
        entry, keys = dict(pd=[[0, 1, 2, 3], [0, 3, 2, 1]], twist=0, axis=0), set()
        for m in (1, -1):
            for axis in (0, 1):
                link = put(entry | {"axis": axis}, filler())
                if len(link.link_components) == 1:
                    keys.add(key_of(as_regina(pd_code(link))))
        self.assertIn(key_of(as_regina(pd)), keys)

    def test_check(self):
        for family in (FAMILY, SECOND, TREFOIL):
            self.assertLess(max(check(family)["outsides"]), 6)

    def test_wrong_change_is_refused(self):
        for k in (0, 1, 2):
            wrong = copy.deepcopy(FAMILY)
            wrong["stages"][k]["change"] = (wrong["stages"][k]["change"] + 1) % len(wrong["stages"][k]["pd"])
            if wrong["stages"][k]["change"] == wrong["stages"][k]["twist"]:
                wrong["stages"][k]["change"] += 1
            with self.assertRaises(AssertionError):
                check(wrong)

    def test_filler_ends_at_its_closure(self):
        """The last change leaves D(X), here for the filler itself, which is not trivial."""
        last = FAMILY["stages"][-1]
        ends = [simplified(put(last, row(last.get("offset", 0)) + filler(t, b), changed=True))
                for t in (False, True) for b in (False, True)]
        goal = simplified(closure(filler()))
        self.assertTrue(any(matches(end, goal) for end in ends if len(end.link_components) == 1))

    def test_partners_with_three_arms(self):
        """X = n + three_arms(a): D(X) is trivial, the determinant is 48(a(a+1) - n) + 17 and the signature 4."""
        for a in (2, 3, 4):
            self.assertTrue(is_unknot(closure(three_arms(a))))
            for n in (-3, -2, 0, 1, a * (a + 1) - 1, a * (a + 1)):
                parts = simplified(put(FAMILY["stages"][0], row(n) + three_arms(a))).deconnect_sum()
                fixed, partner = sorted(map(pd_code, parts), key=determinant)[:2] if len(parts) == 2 else (None, None)
                if determinant(fixed) != 5:
                    fixed, partner = partner, fixed
                self.assertEqual((determinant(fixed), determinant(partner)), (5, 48 * (a * (a + 1) - n) + 17))
                self.assertEqual([int(signatures(k, [()])[0]) for k in (fixed, partner)], [-4, 4])

    def test_rule_for_the_signature(self):
        """If D(X) is the unknot, determinant and signature of the partner are those of the family
        member with some number N. Here X is the outside of a crossing in a table knot."""
        tried = 0
        for name, i in [(name, i) for name in ("7_7", "8_17", "9_42") for i in range(int(name[0]))]:
            pd = [list(x) for x in load(13)[name].pd]
            first, rest = pd[i], pd[:i] + pd[i + 1:]
            around = [first[i] for i in (0, 3, 2, 1)]
            for sw, se, ne, nw in (around, around[1:] + around[:1]):
                objects, ends = join(rest, (sw, se, nw, ne))
                spot = Tangle(2, objects, ends)
                end = closure(spot)
                if len(end.link_components) > 1 or not is_unknot(end):
                    continue
                for family, slope, shift in ((FAMILY, 48, 17), (SECOND, 112, 41)):
                    parts = simplified(put(family["stages"][0], spot)).deconnect_sum()
                    values = sorted(((determinant(pd_code(k)), int(signatures(pd_code(k), [()])[0])) for k in parts),
                                    key=lambda v: v != (5, -4))
                    self.assertEqual((len(values), values[0]), (2, (5, -4)), name)
                    det, signature = values[1]
                    numbers = [n for n in range(-99, 99) if abs(slope * n - shift) == det]
                    self.assertEqual(len(numbers), 1, name)
                    self.assertEqual(signature, 4 if numbers[0] <= 0 else 2, name)
                    tried += 1
        self.assertGreaterEqual(tried, 6)  # tangles with trivial closure, twice each

    def test_circle_does_not_link_the_knot(self):
        """So full twists of the row change one entry of a Seifert matrix, and the signature of the partner can
        change only where the determinant changes sign."""
        for a in (2, 3):
            for n in (0, 1):
                link = put(FAMILY["stages"][0], ring() + row(n) + three_arms(a))
                self.assertEqual(len(link.link_components), 2)
                self.assertEqual(link.linking_matrix()[0][1], 0)

    def test_sphere_that_splits_is_noticed(self):
        """The first outside has the double cover of the fixed knot as a summand. The later ones have none."""
        first, *later = FAMILY["stages"]
        self.assertFalse(is_irreducible(covers(first, 0)[0], tries=5))
        for entry in later:
            self.assertTrue(is_irreducible(covers(entry, 0)[0]))


if __name__ == "__main__":
    unittest.main()
