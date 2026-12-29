"""Negative tests for the new certificates. Each mutation is made in memory."""

import sys
import unittest
from pathlib import Path
from fractions import Fraction
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from extensions.interval.rebuild import constants, read  # noqa: E402
from extensions.interval.verify import TAIL, TARGET, TOP, cut  # noqa: E402
from scales import ENTRY, Scale, check_closed, check_first, check_step  # noqa: E402


def numbers():
    (energy, d, w1, w2), (nu, delta, c, scale) = constants()
    return dict(E=energy, d=d, w1=w1, w2=w2, nu=nu, delta=delta, c=c, C=scale)


class IntervalTests(unittest.TestCase):
    def test_energy_matrix(self):
        w = read("W064")
        w["d0"] -= cut.UNIT
        with patch.object(cut, "read", return_value=w):
            with self.assertRaisesRegex(SystemExit, "in front of the block"):
                cut.energy("W064")

    def test_noise_matrix(self):
        n = read("N064")
        n["S"][0][0] += 1000 * cut.UNIT
        with patch.object(cut, "read", return_value=n):
            with self.assertRaisesRegex(SystemExit, "shortest words"):
                cut.noise("N064")

    def test_two_units_of_end_cost(self):
        def profile(raw):
            d, e, c, ch = (Fraction(raw[k], cut.UNIT) for k in ("d0", "E", "c", "c_hard"))
            a, b = raw["d"]
            weight = c + 399*d + Fraction(601*a + 201*b, 2*cut.UNIT)
            return dict(E=e, d=d, ch=ch, w=weight, eps=Fraction(raw["u"], 4*raw["q"]))

        high = profile(read("W064"))
        low = profile(cut.read(cut.HERE / "W062.json.gz"))
        with patch.object(cut, "TARGET", TARGET):
            self.assertEqual(high["eps"], TOP)
            cut.join_energy([high, low])
            high["w"] -= Fraction(2, cut.UNIT)
            with self.assertRaisesRegex(SystemExit, "too far apart"):
                cut.join_energy([high, low])

    def test_first_cell(self):
        v = read("tables")["V"][0]
        v[0][0] += 1
        with self.assertRaisesRegex(SystemExit, "first table, cell 0, 0"):
            check_first(v, numbers(), cut.FIRST)

    def test_last_step(self):
        data = read("tables")
        data["V"][-1][0][0] += 300
        defect = check_step(1, data["V"][-2], data["W"][-1], data["V"][-1],
                            data["levels"][-1][:4], Scale(numbers(), cut.BETWEEN, 11))
        self.assertIsNotNone(defect)

    def test_overstated_fit(self):
        data = read("tables")
        with self.assertRaisesRegex(SystemExit, "closed form,"):
            check_closed(data["V"][-1], numbers(), cut.BETWEEN, TAIL,
                         Fraction(data["closed"] + 1, ENTRY), 12)

    def test_understated_tail(self):
        data = read("tables")
        with self.assertRaisesRegex(SystemExit, "closed form loses too much"):
            check_closed(data["V"][-1], numbers(), cut.BETWEEN,
                         TAIL._replace(loss=Fraction(1, 220)), Fraction(data["closed"], ENTRY), 12)


if __name__ == "__main__":
    unittest.main()
