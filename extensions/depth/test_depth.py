"""Regression tests for the normalization bound, interpolation and infinite tail."""

import sys
import unittest
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from extensions.depth import rebuild, verify, deptha, settings  # noqa: E402
from extensions.depth.bands import profiles  # noqa: E402
from extensions.depth.verify import cut, scales  # noqa: E402


def read(name):
    return cut.read(verify.HERE / (name + ".json.gz"))


def parameters(cfg):
    with patch.object(rebuild.prior, "reach", cfg):
        (e, d, w1, w2), (nu, delta, c, scale) = rebuild.prior.constants(cfg)
    return dict(E=e, d=d, w1=w1, w2=w2, nu=nu, delta=delta, c=c, C=scale)


class DepthTests(unittest.TestCase):
    def test_endpoint(self):
        self.assertEqual([(cfg.LOW, cfg.TOP) for cfg in profiles()],
                         [(F(17, 250), F(7, 100)), (F(7, 100), F(353, 5000))])
        self.assertEqual(1/(2+settings.TOP), F(5000, 10353))
        self.assertLess(settings.TOP**3/16, min(cfg.TARGET for cfg in profiles()))

    def test_old_length_limits_still_apply(self):
        with patch.object(cut, "HERE", verify.HERE):
            with self.assertRaisesRegex(SystemExit, "energy levels"):
                cut.energy("W070")
            with self.assertRaisesRegex(SystemExit, "noise levels"):
                cut.noise("N070")

    def test_deeper_energy_matrix(self):
        raw = read("W070")
        raw["d0"] -= cut.UNIT
        with patch.object(cut, "read", return_value=raw):
            with self.assertRaisesRegex(SystemExit, "in front of the block"):
                verify.endpoint("W070")

    def test_deeper_noise_matrix(self):
        raw = read("N072")
        raw["S"][0][0] += 1000*cut.UNIT
        with patch.object(cut, "read", return_value=raw):
            with self.assertRaisesRegex(SystemExit, "shortest words"):
                verify.endpoint("N072")

    def test_interpolation_curvature(self):
        # Equal constants at the two nodes make the entire correction visible.
        a = dict(eps=settings.LOW, E=F(1), d=F(1), w=F(1), ch=F(-1))
        b = dict(a, eps=F(9, 125))
        t = settings.TOP
        loss = (t-a["eps"])*(b["eps"]-t)
        mid = verify.interpolate(a, b, t)
        self.assertEqual(mid["d"], 1+loss*F(801, 800))
        self.assertEqual(mid["w"], 1+805*loss*F(801, 800))
        self.assertEqual(mid["ch"], -1+7*loss*F(801, 800))
        n = dict(eps=a["eps"], C=F(2), nu=F(1), c=F(1), delta=F(0))
        mid = verify.interpolate(n, dict(n, eps=b["eps"]), t)
        self.assertEqual(mid["nu"], 1+2*loss)
        self.assertEqual(mid["c"], 1+36*loss)
        with self.assertRaisesRegex(SystemExit, "outside interpolation"):
            verify.interpolate(a, b, F(73, 1000))

    def test_normalization_at_zero(self):
        # At count zero the ordinary payment condition is vacuous.
        # A constant parameter of one also satisfies the slope test.
        table = read("depth")["V"][0]
        with self.assertRaisesRegex(SystemExit, "normalization correction at count 0"):
            verify.first_table(table, parameters(settings), (settings.__name__, [2**24]*801))

    def test_grid_endpoints(self):
        for k in range(801):
            self.assertEqual(min(k//4, 199), min((200*(k+1))//801, 199))

    def test_boundary_is_separate(self):
        data = read("depth")
        table = data["V"][0]
        table[-1][198] = scales.HALF
        with self.assertRaisesRegex(SystemExit, "left edge"):
            verify.first_table(table, parameters(settings), (settings.__name__, data["L"]))

    def test_initial_cell(self):
        data = read("deptha")
        table = data["V"][0]
        table[0][0] += 1
        with self.assertRaisesRegex(SystemExit, "count [0-3], column 0"):
            verify.first_table(table, parameters(deptha), (deptha.__name__, data["L"]))

    def test_internal_gaps(self):
        p = parameters(settings)
        for j in (0, 1, 20):
            scale = verify.InnerScale(p, 71, j)
            extra = (scale.kappa(1)*scale.n**2/13-p["c"])/(p["nu"]+p["delta"])
            self.assertEqual(extra, 871*2**j-71)

    def test_terminal_fit(self):
        data = read("depth")
        tail = scales.Closed(F(3, 10), 4, settings.WIDTH, settings.TAIL)
        with self.assertRaisesRegex(SystemExit, "closed form,"):
            scales.check_closed(data["V"][-1], parameters(settings), 71, tail,
                                F(data["closed"]+1, scales.ENTRY), 20)

    def test_tail_is_needed(self):
        data = read("depth")
        tail = scales.Closed(F(3, 10), 4, settings.WIDTH, settings.TAIL/2)
        with patch.object(scales, "Scale", verify.InnerScale):
            with self.assertRaisesRegex(SystemExit, "closed form loses too much"):
                scales.check_closed(data["V"][-1], parameters(settings), 71, tail,
                                    F(data["closed"], scales.ENTRY), 20)


if __name__ == "__main__":
    unittest.main()
