"""python -m unittest tests.test_plumbing"""
import unittest

from knotknower.plumbing import dot, embeddings, room, start, tail
from knotknower.twobridge import signature_size


class Plumbing(unittest.TestCase):
    def test_partners_of_4_1(self):
        """2 changes are ruled out for L_n, T_n and the published K_n, and for their sums with 4_1, for every even n >= 6."""
        for a, b, rest in ((46, 21, [3, 2, 2, 2, 2, 5]), (76, 33, [3, 2, 2, 5, 2, 2]), (94, 41, [3, 2, 2, 4, 2, 3])):
            self.assertEqual(tail(a, b), rest)
            for extra in ((), (2, 3)):
                self.assertEqual(start(rest, extra), 6)
                places = room(rest, extra)
                self.assertTrue(places)
                self.assertFalse(any(places))

    def test_partners_of_6_2(self):
        """V_n needs 3 for every odd n >= 9."""
        rest = tail(60, 13, odd=True)
        self.assertEqual((rest, start(rest)), ([5, 3, 3, 2], 8))
        self.assertFalse(any(room(rest)))

    def test_other_families(self):
        """Y_n and W_n for even n >= 6, and U_n and Z_n for even n >= 8, which have n - 2 twos."""
        for a, b, odd in ((30, 13, False), (100, 37, False), (60, 37, True), (100, 73, True)):
            rest = tail(a, b, odd)
            self.assertEqual(start(rest), 6)
            self.assertFalse(any(room(rest)))

    def test_controls(self):
        """The published partners R_n of 3_1 need 3. P_-n and Q_-n need only 2, so the method must leave room for them."""
        self.assertFalse(any(room(tail(104, 37))))
        self.assertTrue(any(room(tail(48, 17))))
        self.assertTrue(any(room(tail(112, 41))))

    def test_an_embedding_by_hand(self):
        """All products are right, and an embedding made by hand is in the list."""
        entries, joined, size = [3, 2, 2, 2, 2, 5], [True] * 6, 9
        found = embeddings(entries, joined, size)
        for vs in found:
            for i, v in enumerate(vs):
                self.assertEqual([dot(v, w) for w in vs], [entries[i] if j == i else -(abs(i - j) == 1) for j in range(6)])
        # Three unit vectors, a chain of four differences leaving from one of them, and a last vector.
        name = lambda vs: tuple(sorted(max(c, tuple(-x for x in c)) for c in zip(*vs)))
        unit = lambda *plus: tuple(sum((x > 0) - (x < 0) for x in plus if abs(x) == i + 1) for i in range(size))
        by_hand = [unit(1, 2, 3), unit(-3, 4), unit(-4, 5), unit(-5, 6), unit(-6, 7), unit(-7, 8, 9, 1, -2)]
        self.assertIn(name(by_hand), [name(vs) for vs in found])

    def test_signature(self):
        for n in range(2, 12, 2):
            self.assertEqual(signature_size(46 * n + 21, 11 * n + 5), 4)


if __name__ == "__main__":
    unittest.main()
