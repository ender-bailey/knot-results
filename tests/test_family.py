"""The certificates for infinite families, and that wrong ones are refused."""
import copy
import json
import unittest
from collections import namedtuple

import snappy
from database_knotinfo import link_list
from spherogram import RationalTangle

from knotknower.atlas import RESULTS
from knotknower.family import check, member
from knotknower.genus import genus_excludes
from knotknower.goeritz import signatures
from knotknower.knotinfo import load
from knotknower.twist import twisted
from knotknower.twobridge import FAMILIES, even_entries, fraction, has_u_one, needs_three_with_5_1, signature_size

FILES = sorted((RESULTS / "certificates").glob("family_*.json"))


class Families(unittest.TestCase):
    def test_certificates(self):
        self.assertTrue(FILES)
        for path in FILES:
            with self.subTest(path.name):
                self.assertEqual(check(json.loads(path.read_text())), 3)

    def test_wrong_certificates_are_refused(self):
        good = json.loads((RESULTS / "certificates" / "family_5_1_8_2.json").read_text())
        # Two neighbours in one twist region can have the same effect. No other crossing may pass.
        for stage, accepted in enumerate(({0, 2}, {11, 13}, {7})):
            entry = good["stages"][stage]
            for i in set(range(len(entry["pd"]))) - {entry["twist"]} - accepted:
                bad = copy.deepcopy(good)
                bad["stages"][stage]["change"] = i
                with self.subTest(stage=stage, change=i), self.assertRaises(AssertionError):
                    check(bad)
        bad = copy.deepcopy(good)
        bad["partner"]["offset"] += 2  # the right knots with the wrong numbers
        with self.assertRaises(AssertionError):
            check(bad)

    def test_signatures(self):
        good = json.loads((RESULTS / "certificates" / "family_5_1_8_2.json").read_text())
        for m in (-4, -3, 0):
            self.assertEqual([int(signatures(p, [()])[0]) for p in member(good, m)], [-4, 4])
        other = json.loads((RESULTS / "certificates" / "family_5_1_9_20.json").read_text())
        for n in (0, -1, -3):
            self.assertEqual([int(signatures(p, [()])[0]) for p in member(other, 1 - n)], [-4, 4])

    def test_separate_routes(self):
        good = json.loads((RESULTS / "certificates" / "family_5_1_9_20.json").read_text())
        for stage in (1, 2):
            bad = copy.deepcopy(good)
            bad["stages"][stage]["links"].reverse()  # each parity with the route of the other
            with self.subTest(stage=stage), self.assertRaises(AssertionError):
                check(bad)
        bad = copy.deepcopy(good)
        bad["stages"][2]["links"][0][1] = 0
        with self.assertRaises(AssertionError):
            check(bad)


class TwoBridge(unittest.TestCase):
    def test_table(self):
        """Against KnotInfo: u = 1 or not, and the signature, for every two-bridge knot listed there."""
        count = 0
        for row in link_list()[2:]:
            text = row["two_bridge_notation"].strip("{}[]() ").replace(",", "/")
            if "/" not in text:
                continue
            p, q = map(int, text.split("/")[:2])
            if p > 1:
                count += 1
                self.assertEqual(has_u_one(p, q), row["unknotting_number"] == "1", row["name"])
                self.assertEqual(signature_size(p, q), abs(int(row["signature"])), row["name"])
        self.assertGreater(count, 700)

    def test_families(self):
        """The partners in the certificates are the two-bridge knots we say, and have u >= 2."""
        for name, tail, numbers in (("8_2", FAMILIES["P"], lambda m: m), ("9_20", FAMILIES["Q"], lambda m: 1 - m)):
            partner = json.loads((RESULTS / "certificates" / f"family_5_1_{name}.json").read_text())["partner"]
            for m in range(-3, 5):
                p, q = fraction((numbers(m), *tail))
                self.assertFalse(has_u_one(p, q))
                ours = twisted(partner["pd"], partner["twist"], m + partner.get("offset", 0), partner["axis"])
                want = RationalTangle(q, p).denominator_closure()
                self.assertTrue(snappy.Link(ours).exterior().is_isometric_to(want.exterior()), (name, m))

    def test_two_changes_are_enough(self):
        """P_n and Q_n are one crossing change away from the same knot with u = 1."""
        other = {"P": (3, 5), "Q": (3, 4, 3)}
        for n in range(-50, 51):
            for name, tail in FAMILIES.items():
                self.assertEqual(fraction((n, *other[name], -1, 2)), fraction((n, *tail)))
                p, q = fraction((n, *other[name], 1, 2))
                self.assertEqual((p, abs(q)), (abs(8 * n - 3), 8))
                self.assertTrue(has_u_one(p, q))

    def test_three_changes_needed(self):
        """The rule at the prime 5 agrees with the linking form of diagrams, for both mirror images."""
        Knot = namedtuple("Knot", "name signature")
        Knot.pd = property(lambda self: diagrams[self.name])
        first, diagrams = load(13)["5_1"], {}
        for tail in FAMILIES.values():
            for n in range(-16, 17):
                p, q = fraction((n, *tail))
                link = RationalTangle(p, q).numerator_closure()
                name = f"{n} {tail}"
                diagrams[name] = [list(x) for x in link.PD_code(min_strand_index=1)]
                knot = Knot(name, int(signatures(diagrams[name], [()])[0]))
                for sign in (1, -1):
                    half = (first.signature + sign * knot.signature) // 2
                    # n negative changes raise the signature by at most 2 each, and p positive ones lower it.
                    patterns = [(2 - m, m) for m in range(3) if m - 2 <= half <= m]
                    excluded = all(genus_excludes([(first, 1), (knot, sign)], *x) for x in patterns)
                    if patterns:
                        self.assertEqual(excluded, needs_three_with_5_1(p, q), (name, sign))

    def test_even_entries(self):
        for tail in FAMILIES.values():
            for n in range(-40, 1):
                p, q = fraction((n, *tail))
                self.assertEqual(fraction(even_entries(p, q))[0], p)
                self.assertEqual(signature_size(p, q), 4)


if __name__ == "__main__":
    unittest.main()
