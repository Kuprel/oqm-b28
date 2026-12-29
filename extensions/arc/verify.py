#!/usr/bin/env python3
"""Check all eight nodes and the interpolation inequalities with exact rationals."""
import sys
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.front import settings as cfg, verify as front  # noqa: E402
from extensions.band import verify as band  # noqa: E402

require = front.require


def node(name):
    if name.endswith("Arc"):
        with patch.object(front, "HERE", HERE):
            return front.node(name)
    if name.startswith("N078"):
        return band.node(name)
    return front.node(name)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    names = ("W084", "W082Arc", "W080Arc", "W078Arc", "N084", "N078", "N084Plus", "N078Plus")
    with ProcessPoolExecutor(args.jobs) as pool:
        count, nodes = 0, []
        for name, (number, data) in zip(names, pool.map(node, names), strict=True):
            print(f"{name} passed {number} matrix tests at ε = {data['eps']}", flush=True)
            require(data["eps"] == F(int(name[1:4]), 1000), "wrong endpoint")
            count += number
            nodes.append(data)
        print(f"All {count} matrix tests passed.")
        for i in range(3):
            band.energy(nodes[i], nodes[i+1], cfg)
        n, m, u, v = nodes[4:]
        values = front.profile(nodes[0], n, u)
        band.noise(n, m, values["nu"], values["delta"], values["c"], False)
        band.noise(u, v, *cfg.PLUS, True)
        print("All three energy intervals and both noise interpolations passed.")
        data = front.depth.cut.read(front.HERE / f"{cfg.TABLE}.json.gz")
        weights = list(zip(*(data[k] for k in "LGTR"), strict=True))
        require(weights == cfg.WEIGHTS and len(data["levels"]) == cfg.LEVELS, "table parameters")
        tail = front.depth.scales.Closed(F(3, 10), 4, cfg.WIDTH, cfg.TAIL)
        with patch.object(front.depth.scales, "check_first", front.first_table), \
                patch.object(front.depth.scales, "Scale", front.depth.InnerScale):
            low = front.depth.scales.check_tables(pool, data, values, 71, None, tail)
        require(low >= cfg.TARGET and (1-cfg.TOP)*(1-6*cfg.TOP) >= cfg.TARGET, "short or long chains")
        print(f"The long-chain lower bound is {low}.")
        print(f"D_n(ε)² ≥ {cfg.TARGET} I for every n and 39/500 ≤ ε ≤ {cfg.TOP}.")


if __name__ == "__main__":
    main()
