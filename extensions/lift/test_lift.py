"""Regression tests for the extra coordinate and the finite determinant window."""
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from extensions.lift import rebuild, settings as cfg, verify  # noqa: E402
from extensions.depth.test_depth import parameters  # noqa: E402


class LiftTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = verify.depth.cut.read(verify.HERE / "lift.json.gz")
        cls.table = cls.data["V"][0]
        cls.cost = parameters(cfg)

    def test_endpoint(self):
        self.assertEqual(1/(2+cfg.TOP), F(50000, 103553))
        self.assertLess(cfg.TOP**3/16, cfg.TARGET)
        self.assertGreater(F(self.data["closed"], 131072) - cfg.TAIL, cfg.TARGET)

    def test_zero_neighbors(self):
        # At zero hits the first coordinate alone would give no information.
        # Dropping the noise weight violates the first unequal-count test.
        bad = [(0, 0, 2**40), *cfg.WEIGHTS[1:]]
        with patch.object(cfg, "WEIGHTS", bad):
            with self.assertRaisesRegex(SystemExit, "change from 0 to 1"):
                verify.first_table(self.table, self.cost, None)
            with self.assertRaisesRegex(ValueError, "invalid change from 0 to 1"):
                rebuild.base(cfg.PROFILE, tuple(self.cost[x] for x in ("nu", "delta", "c", "C")), cfg)

    def test_norm(self):
        u, g, _ = cfg.WEIGHTS[0]
        with patch.object(cfg, "WEIGHTS", [(u, g, 2**40), *cfg.WEIGHTS[1:]]):
            with self.assertRaisesRegex(SystemExit, "norm at count 0"):
                verify.first_table(self.table, self.cost, None)

    def test_wrong_majorant(self):
        _, g, r = cfg.WEIGHTS[1]
        with patch.object(cfg, "WEIGHTS", [cfg.WEIGHTS[0], (g+1, g, r), *cfg.WEIGHTS[2:]]):
            with self.assertRaisesRegex(SystemExit, "norm at count 1"):
                verify.first_table(self.table, self.cost, None)

    def test_corrupted_terminal_cell(self):
        bad = [row.copy() for row in self.table]
        bad[0][199] = 65536
        with self.assertRaisesRegex(SystemExit, "count 0, column 199"):
            verify.first_table(bad, self.cost, None)

    def test_finite_limits(self):
        raw = verify.depth.cut.read(verify.depth.HERE / "W072.json.gz")
        c, d = (F(raw[key], 2**44) for key in ("c_hard", "d0"))
        self.assertEqual(-c, F(247781, 524288))
        self.assertEqual(d, F(1643843699, 17592186044416))
        for e, length in [(F(6, 47), 148), (F(16, 125), 146), (F(1, 12), 2132), (F(367, 5000), 4960)]:
            a = (e-F(9, 125))**2 + d
            self.assertLess(length*a, 7*d-c)
            self.assertGreater((length+1)*a, 7*d-c)


if __name__ == "__main__":
    unittest.main()
