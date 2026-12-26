"""The step law for Alexander polynomials (docs/step-law.md), checked on the certificates without Lean."""
import unittest
from fractions import Fraction
from pathlib import Path

from cypari import pari

from knotknower import normlaw, steplaw

ROOT = Path(__file__).resolve().parents[1] / "results/certificates"


class NormLaw(unittest.TestCase):
    def test_certificates(self):
        for name in ("4_1_13a1475", "4_1_13a1295", "6_2_11a144", "7_7_9_13"):
            rows = normlaw.certificate(ROOT / f"family_{name}.json")
            self.assertEqual(len(rows), 6)
            self.assertTrue(all(holds for _, _, holds, _ in rows), name)
            self.assertEqual(len({sign for *_, sign in rows}), 1, name)

    def test_norms(self):
        square = normlaw.SQUARE
        self.assertTrue(normlaw.is_norm(square * pari("(2*t - 1) * (2/t - 1)")))
        self.assertFalse(normlaw.is_norm(square * pari("t - 1 + 1/t")))
        self.assertFalse(normlaw.is_norm(2 * square))
        self.assertFalse(normlaw.is_norm(pari("t - 1 + 1/t")))

    def test_filter(self):
        for name in ("4_1 # L", "3_1 # R", "6_2 # V"):
            s, r, outer = steplaw.KNOWN[name]
            self.assertEqual(normlaw.judge((s, r, tuple(-c for c in outer), -1))[1:], (False, True), name)
        # The determinants allow two more changes here, the polynomials don't.
        job = next(j for j in normlaw.families((7, 3), Fraction(0), (4, 4))
                   if steplaw.two_more(steplaw.lines(*j)[1]) and not normlaw.judge(j)[2])
        self.assertTrue(job)


if __name__ == "__main__":
    unittest.main()
