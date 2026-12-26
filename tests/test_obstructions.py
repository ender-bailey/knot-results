import unittest
from dataclasses import replace

import numpy as np
import snappy

from knotknower import nonalternating
from knotknower import obstructions as o
from knotknower.knotinfo import load
from knotknower.modulerank import module_rank

# Owens, arXiv:math/0506485, Corollary 2: u = 3 by correction terms.
OWENS = {"9_10", "9_13", "9_35", "9_38", "10_53", "10_101", "10_120"}


class Obstructions(unittest.TestCase):
    def test_single_knots(self):
        """No contradiction with KnotInfo, and Owens' list comes out exactly."""
        found = set()
        for k in load().values():
            for r in (1, 2):
                methods = {o.excludes([(k, e)], r) for e in (1, -1)}
                self.assertEqual(len(methods), 1, k.name)
                method = methods.pop()
                if method:
                    self.assertGreater(k.u_high, r, k.name)
                if r == 2 and method and "correction" in method:
                    found.add(k.name)
            self.assertLessEqual(module_rank(k.name), k.u_high)
        self.assertEqual(found, OWENS)

    def test_three_changes(self):
        """u = 4 for 11a365 (Owens) and 12a107 (Lee), while 9_3 = K9a38 has u = 3."""
        for name, excluded in (("K11a365", True), ("K12a107", True), ("K9a38", False)):
            pd = tuple(map(tuple, snappy.Manifold(name).link().PD_code(min_strand_index=1)))
            G, correction = next(iter(o._colourings(pd)))
            sigma = int(np.sign(np.linalg.eigvalsh(G.astype(float))).sum()) - correction
            knot = replace(load()["3_1"], name=name, pd=pd, signature=sigma, steps=(), tau=-sigma // 2, s=-sigma)
            self.assertEqual(abs(sigma), 6, name)
            self.assertEqual(o.excludes([(knot, 1)], 3) is not None, excluded, name)

    def test_non_alternating(self):
        """Every table passes its checks, and Owens' Corollary 4 on 10_145 comes out."""
        knots = load()
        for k in knots.values():
            self.assertIsNotNone(o.corrections(k, 1), k.name)
        self.assertTrue(o.corrections_exclude([(knots["10_145"], 1)], 1, 1))
        self.assertFalse(o.corrections_exclude([(knots["10_139"], 1)], 1, 1))

    def test_casson_walker(self):
        """The Jones polynomial formula agrees with Goeritz matrices up to 9 crossings, where
        every cover is an L-space."""
        for k in load().values():
            if k.crossings <= 9:
                self.assertEqual(int(o.corrections(k, 1)[1].sum()), nonalternating.casson_walker_sum(k), k.name)

    def test_published_failures(self):
        """Sums known to need at most 3 changes must not be excluded at 3."""
        knots = load()
        for a, b, limit in (("4_1", "9_10", 3), ("5_1", "8_2", 3), ("3_1", "10_6", 3), ("7_1", "7_1", 5)):
            sums = [[(knots[a], 1), (knots[b], e)] for e in (1, -1)]
            self.assertTrue(any(o.excludes(s, limit) is None for s in sums), (a, b))
        self.assertTrue(o.excludes([(knots["4_1"], 1), (knots["9_10"], 1)], 2))


if __name__ == "__main__":
    unittest.main()
