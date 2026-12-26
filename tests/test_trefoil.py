"""Trefoil partners with three arms. Takes about half a minute."""
import json
import unittest

from knotknower.atlas import RESULTS
from knotknower.ball import determinant, pd_code, put, row, simplified, three_arms
from knotknower.goeritz import signatures
from knotknower.trefoil import FIGURE_EIGHT, NEW_FIGURE_EIGHT, THIRD_FIGURE_EIGHT, correction_terms, needs_three

FAMILY = json.loads((RESULTS / "certificates" / "family_3_1_10_6.json").read_text())


class Trefoil(unittest.TestCase):
    def test_published_family(self):
        """arXiv:2611.29233: 2 changes are ruled out for m = 2, 4 and m >= 6."""
        self.assertEqual([m for m in range(12) if needs_three(m)], [2, 4, 6, 7, 8, 9, 10, 11])

    def test_same_terms_with_three_arms(self):
        for number in (1, 2, 4):
            (_, one), (_, two) = correction_terms(number), correction_terms(number, 2)
            self.assertEqual(sorted(one.ravel()), sorted(two.ravel()))
            self.assertEqual(needs_three(number, 2), number != 1)

    def test_other_mirror_form_differs(self):
        (_, one), (_, two) = correction_terms(8), correction_terms(8, 2, -1)
        self.assertNotEqual(sorted(one.ravel()), sorted(two.ravel()))
        self.assertTrue(needs_three(8, 2, -1))

    def test_figure_eight(self):
        """arXiv:2603.07955: 3 changes for even N, and for even N >= 8 with arms 1/2 and -1/3 (Remark 5E.3)."""
        for number in (2, 4):
            self.assertTrue(needs_three(number, base=FIGURE_EIGHT))
            self.assertTrue(needs_three(number, 2, 1, FIGURE_EIGHT))
        self.assertTrue(needs_three(8, 2, -1, FIGURE_EIGHT))

    def test_new_family_of_figure_eight(self):
        """L_N, T_N and their versions with arms 1/2 and 1/3 need 3 changes for N = 2, 6 and 8. N = 4 stays open."""
        for a in (None, 2):
            for base in (NEW_FIGURE_EIGHT, THIRD_FIGURE_EIGHT):
                self.assertEqual([N for N in (2, 4, 6, 8) if needs_three(N, a, 1, base)], [2, 6, 8])
        new = json.loads((RESULTS / "certificates" / "family_4_1_13a1475.json").read_text())
        for a, number in ((2, 2), (3, 6)):  # this certificate has the mirror images
            parts = simplified(put(new["stages"][0], -(row(number + a * (a + 1)) + three_arms(a)))).deconnect_sum()
            values = sorted((determinant(pd_code(k)), int(signatures(pd_code(k), [()])[0])) for k in parts)
            self.assertEqual(values, [(5, 0), (46 * number + 21, 4)])

    def test_numbers_match_the_diagrams(self):
        """N = n - a(a+1) for three_arms(a), and N = n + a(a+1) for its mirror image."""
        for a, sign, number in ((2, 1, 2), (2, 1, 4), (2, -1, 8), (3, 1, 2)):
            tangle = row(number + sign * a * (a + 1)) + (three_arms(a) if sign > 0 else -three_arms(a))
            parts = simplified(put(FAMILY["stages"][0], tangle)).deconnect_sum()
            values = sorted((determinant(pd_code(k)), int(signatures(pd_code(k), [()])[0])) for k in parts)
            self.assertEqual(values, [(3, 2), (104 * number + 37, -4)])


if __name__ == "__main__":
    unittest.main()
