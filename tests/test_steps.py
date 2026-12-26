"""The step law of docs/step-law.md, checked on the certificates without Lean."""
import json
import re
import subprocess
import sys
import unittest
from math import isqrt
from pathlib import Path

import numpy as np

from knotknower import steplaw
from knotknower.goeritz import _matrices, _signs, vectors
from knotknower.twist import twisted

ROOT = Path(__file__).resolve().parents[1]


def size(pd, chosen):
    """The determinant of the knot, from the other colouring where the table in Lean may use either."""
    V, eta = vectors(pd, shift=1)
    return round(abs(np.linalg.det(_matrices(V, _signs(eta, [chosen]))[0])))


def line(values, m):
    """(a, b) up to sign with |a m + b| equal to three given values at m, m + 1 and m + 2."""
    for sign in (1, -1):
        a = sign * values[1] - values[0]
        if abs(values[0] + 2 * a) == values[2]:
            return a, values[0] - a * m
    raise AssertionError("not a line")


class StepLaw(unittest.TestCase):
    def test_certificates(self):
        table = (ROOT / "lean/KnotCert/StepTable.lean").read_text()
        names = re.findall(r"/-- (.*?): the three changes of `results/certificates/(.*?)\.json`\. -/\ndef (\w)_stages", table)
        self.assertEqual(len(names), 15)
        for _, file, name in names:
            stages = json.loads((ROOT / "results/certificates" / f"{file}.json").read_text())["stages"]
            roots = []
            for entry in stages:
                pairs = []
                for chosen in ((), (entry.get("change", 0),)):
                    rows = [twisted(entry["pd"], entry["twist"], m, entry["axis"]) for m in (5, 6, 7)]
                    pairs.append(line([size(pd, chosen) for pd in rows], 5))
                (a, b), (c, d) = pairs
                square = abs(a * d - c * b)
                self.assertEqual(2 * isqrt(square // 2) ** 2, square)
                roots.append(isqrt(square // 2))
            self.assertIn(f"{name}_stages.map (·.root) = {roots}", table)

    def test_table_is_current(self):
        before = (ROOT / "lean/KnotCert/StepTable.lean").read_text()
        code = "import runpy, sys; from pathlib import Path; w = Path.write_text; out = []; " \
               "Path.write_text = lambda self, text: out.append(text); " \
               f"sys.argv = ['steps.py']; runpy.run_path({str(ROOT / 'lean/tools/steps.py')!r}, run_name='__main__'); " \
               f"sys.exit(out != [Path({str(ROOT / 'lean/KnotCert/StepTable.lean')!r}).read_text()])"
        self.assertEqual(subprocess.run([sys.executable, "-c", code], capture_output=True).returncode, 0)
        self.assertEqual(before, (ROOT / "lean/KnotCert/StepTable.lean").read_text())

    def test_filter(self):
        for name, (s, r, outer) in steplaw.KNOWN.items():
            partner, middle = steplaw.lines(s, r, [-c for c in outer], -1)
            whole = tuple(s.denominator * p for p in partner)
            self.assertEqual(steplaw.root(whole, middle), s.denominator * r.denominator, name)
            self.assertTrue(steplaw.two_more(middle), name)
        # 9_13 with 7_7 and 8_13: the second middle knot can't be the last one for every n.
        self.assertFalse(steplaw.one_more((160, 63)) or steplaw.one_more((160, 143)))
        self.assertTrue(steplaw.one_more((72, -25)))
        self.assertFalse(steplaw.two_more((2 * 3 * 13, 5)))


if __name__ == "__main__":
    unittest.main()
