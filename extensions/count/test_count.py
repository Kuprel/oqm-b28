"""Corrupt one part of a certificate at a time, keeping the stored files intact."""

import sys
import unittest
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from extensions.count import reach, rebuild, settings, verify  # noqa: E402
from extensions.count.verify import cut, scales  # noqa: E402


def numbers(cfg):
    (e, d, w1, w2), (nu, delta, c, scale) = rebuild.constants(cfg)
    return dict(E=e, d=d, w1=w1, w2=w2, nu=nu, delta=delta, c=c, C=scale)


class CountTests(unittest.TestCase):
    def test_energy_matrix(self):
        w = rebuild.read("W068")
        w["d0"] -= cut.UNIT
        with patch.object(cut, "read", return_value=w):
            with self.assertRaisesRegex(SystemExit, "in front of the block"):
                cut.energy("W068")

    def test_noise_matrix(self):
        n = rebuild.read("N066")
        n["S"][0][0] += 1000*cut.UNIT
        with patch.object(cut, "read", return_value=n):
            with self.assertRaisesRegex(SystemExit, "shortest words"):
                cut.noise("N066")

    def test_endpoint_checks_alone_are_insufficient(self):
        # The altered cost covers both endpoints but misses an interior maximum.
        def energy(node):
            x = rebuild.read(node)
            d, e, c, ch = (F(x[k], cut.UNIT) for k in ("d0", "E", "c", "c_hard"))
            a, b = x["d"]
            w = c + 399*d + F(601*a + 201*b, 2*cut.UNIT)
            return dict(E=e, d=d, ch=ch, w=w, eps=F(x["u"], 4*x["q"]))

        a, b = energy("W068"), energy("W066")
        verify.energy_pair(a, b, reach)
        e, d, w1, _ = reach.PROFILE
        w2 = max(x["w"] + 41*x["d"] - 12*x["eps"]**2 for x in (a, b))
        d = max(a["d"], b["d"])
        with patch.object(reach, "PROFILE", (e, d, w1, w2)):
            with self.assertRaisesRegex(SystemExit, "interpolation at 846 bonds"):
                verify.energy_pair(a, b, reach)

    def test_reconstruct_profiles_and_first_tables(self):
        for cfg in settings, reach:
            with self.subTest(interval=cfg.NAME):
                first = rebuild.base(*rebuild.constants(cfg), cfg)
                data = rebuild.read(cfg.TABLE)
                for field in ["A", "B", "L", "v"]:
                    self.assertEqual(first[field], data[field])
                self.assertEqual(first["V"][0], data["V"][0])

    def test_missing_right_endpoint(self):
        data = rebuild.read("tables")
        with self.assertRaisesRegex(SystemExit, "missing count"):
            verify.first_table(data["V"][0], numbers(settings), (False, data["L"][:-1]))

    def test_profile_slope(self):
        data = rebuild.read("reach")
        data["L"][799:] = [0, 2**24]
        with self.assertRaisesRegex(SystemExit, "slope limit"):
            verify.first_table(data["V"][0], numbers(reach), (True, data["L"]))

    def test_payment(self):
        data = rebuild.read("tables")
        with self.assertRaisesRegex(SystemExit, "payment at count 1"):
            verify.first_table(data["V"][0], numbers(settings), (False, [2**24]*801))

    def test_first_cell(self):
        data = rebuild.read("reach")
        data["V"][0][0][0] += 1
        with self.assertRaisesRegex(SystemExit, "count [0-3], column 0"):
            verify.first_table(data["V"][0], numbers(reach), (True, data["L"]))

    def test_last_step(self):
        data = rebuild.read("reach")
        data["V"][-1][0][0] += 300
        defect = scales.check_step(1, data["V"][-2], data["W"][-1], data["V"][-1],
                                   data["levels"][-1][:4], scales.Scale(numbers(reach), cut.BETWEEN, 19))
        self.assertIsNotNone(defect)

    def test_terminal_fit(self):
        data = rebuild.read("reach")
        tail = scales.Closed(F(3, 10), 4, reach.WIDTH, reach.TAIL)
        with self.assertRaisesRegex(SystemExit, "closed form,"):
            scales.check_closed(data["V"][-1], numbers(reach), cut.BETWEEN, tail,
                                F(data["closed"]+1, scales.ENTRY), 20)

    def test_tail_loss(self):
        data = rebuild.read("reach")
        tail = scales.Closed(F(3, 10), 4, reach.WIDTH, reach.TAIL/2)
        with self.assertRaisesRegex(SystemExit, "closed form loses too much"):
            scales.check_closed(data["V"][-1], numbers(reach), cut.BETWEEN, tail,
                                F(data["closed"], scales.ENTRY), 20)


if __name__ == "__main__":
    unittest.main()
