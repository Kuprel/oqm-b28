#!/usr/bin/env python3
"""Check every matrix, the interpolation and the rational count estimates."""
import sys
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.depth import verify as depth  # noqa: E402
from extensions.depth.verify import require  # noqa: E402
from extensions.peak import verify as peak  # noqa: E402
from extensions.field import operators, settings  # noqa: E402

band = peak.band


def node(label):
    if label.startswith("B"):
        return operators.noise(label)
    if label in ("N090", "G090"):
        return peak.node(label)
    with patch.object(peak, "HERE", HERE):
        return peak.node(label)


def profile(n, b, cfg):
    """Only the count estimate used at the doubling steps needs the end correction."""
    e, d, w1, w2 = cfg.PROFILE
    nu, dn, c12 = cfg.NOISE
    require(n["C"] == b["C"] and min(nu, dn, c12) >= 0, "noise scale")
    require(n["nu"] == nu and n["delta"] == dn and n["c"] <= 10*nu+2*c12, "noise cost")
    require((b["nu"], b["delta"]-5, b["c"]) == cfg.PLUS, "extra cost")
    return n | dict(c=10*nu+2*c12, E=e, d=d, w1=w1, w2=w2)


def verify(labels, check, cfg, folder, lower):
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")

    def refund(e):
        require(lower <= e <= cfg.TOP, "wrong endpoint")
        return F(68, 25)*(cfg.TOP-e)

    with ProcessPoolExecutor(args.jobs) as pool, patch.object(peak, "cfg", cfg), patch.object(peak, "refund", refund):
        nodes, count = [], 0
        for name, (number, data) in zip(labels, pool.map(check, labels), strict=True):
            print(f"{name} passed {number} matrix tests at ε = {data['eps']}", flush=True)
            require(data["eps"] == (cfg.TOP if len(nodes) < 4 else lower), "wrong endpoint")
            nodes.append(data)
            count += number
        print(f"All {count} matrices passed.", flush=True)
        values = profile(nodes[1], nodes[2], cfg)
        peak.energy(nodes[0], nodes[4])
        band.noise(nodes[1], peak.adjusted(nodes[5]), values["nu"], values["delta"], values["c"], False)
        band.noise(nodes[2], peak.adjusted(nodes[6]), *cfg.PLUS, True)
        n, d, c, scale = cfg.GATE
        gate = nodes[3]
        require((gate["nu"], gate["delta"], gate["C"]) == (n, d, scale), "wrong count costs")
        require(max(gate["c"], 71*(n+d)) <= 10*n + 2*c, "count end costs")
        gate = gate | dict(c=10*n + 2*c)
        band.noise(nodes[3], nodes[7], n, d, gate["c"], False)
        print("Energy and all three noise interpolations passed on the full interval.", flush=True)
        data = depth.cut.read(folder / f"{cfg.TABLE}.json.gz")
        weights = list(zip(*(data[k] for k in "LGTR"), strict=True))
        require(weights == cfg.WEIGHTS, "weight files differ")
        require(len(data["levels"]) == cfg.LEVELS, "wrong number of steps")
        tail = depth.scales.Closed(F(3, 10), 4, cfg.WIDTH, cfg.TAIL)
        with patch.object(depth.scales, "check_first", peak.first_table), patch.object(depth.scales, "Scale", depth.InnerScale):
            low = depth.scales.check_tables(pool, data, gate, 71, values, tail)
        require(low >= cfg.TARGET, "insufficient margin")
        require((1-cfg.TOP)*(1-6*cfg.TOP) >= cfg.TARGET, "tiny chains")
        require(cfg.TOP**3/16 <= cfg.TARGET, "cubic bound")
        print(f"The long-chain lower bound is {low}.")
        print(f"D_n(ε)² ≥ {cfg.TARGET} I for every n and {lower} ≤ ε ≤ {cfg.TOP}.", flush=True)


if __name__ == "__main__":
    require(settings.TOP == F(23, 250), "wrong upper endpoint")
    verify(("W092", "N092", "B092", "G092", "W090Final", "N090", "B090", "G090"),
           node, settings, HERE, F(9, 100))
