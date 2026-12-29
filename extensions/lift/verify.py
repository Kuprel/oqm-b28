#!/usr/bin/env python3
"""Independent rational check of the matrices, the lifted weights and every table."""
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
from extensions.lift import settings as cfg  # noqa: E402


def first_table(table, numbers, spec):
    """Check the geometric inequality at the least possible Hamming distance."""
    e, w1, w2, d = (numbers[k] for k in ("E", "w1", "w2", "d"))
    c, nu, dn, C = (numbers[k] for k in ("c", "nu", "delta", "C"))
    require(min(e, C, d) >= 0, "bad sign")
    require(max(table[0][0], table[-1][-1]) <= 65536, "outer corners")
    for j, v in enumerate(table[-1]):
        require(F(v-65536, 131072) <= e*F(199-j, 200)-w1, "left edge")
    require(len(cfg.WEIGHTS) == 801, "missing count")
    require(all(type(v) is int and v >= 0 for row in cfg.WEIGHTS for v in row), "invalid weights")
    weights = [(F(u, 2**40), F(g, 2**40), F(r, 2**40)) for u, g, r in cfg.WEIGHTS]
    pairs = 0
    for k, (u, g, r) in enumerate(weights):
        require(u <= g and k*u**2+C*g**2+r**2 <= 1, f"norm at count {k}")
        for l in range(k+1, min(k+14, 801)):
            v, h, s = weights[l]
            require(g*h >= u*v, "wrong sign of the distance coefficient")
            # The exact remainder is at least r, respectively s. Expand the
            # squared distance at overlap k using two unit vectors.
            dist = 2*(1 - (r*s + C*g*h + k*u*v))
            require(dist <= g*h*(l-k), f"change from {k} to {l}")
            pairs += 1
        charge = (800*nu+k*dn+c)*g*g
        cost = w2+d*(800-F(k+1, 2))
        for j, entry in enumerate(table[min(k//4, 199)]):
            right = F(4*j+3, 800) if j < 199 else F(1)
            bound = k*u*u*(e*(1-right)-cost) - charge
            require(F(entry-65536, 131072) <= bound, f"count {k}, column {j}")
    print(f"All 801 norms, {pairs:,} count pairs and 160,200 first-table bounds passed.", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    require(cfg.LOW == F(353, 5000), "gap to previous bound")
    labels = [kind+tag for kind in ("W", "N") for tag in cfg.INPUTS[kind]]
    with ProcessPoolExecutor(args.jobs) as pool:
        count, nodes = 0, {}
        for name, (number, data) in zip(labels, pool.map(depth.endpoint, labels)):
            print(f"{name} passed {number} matrix tests at ε = {data['eps']}", flush=True)
            require(data["eps"] == F(int(name[1:]), 1000), "wrong endpoint")
            count += number
            nodes[name] = data
        print(f"All {count} matrices passed.", flush=True)
        table = depth.cut.read(HERE / f"{cfg.TABLE}.json.gz")
        weights = list(zip(table["L"], table["G"], table["R"], strict=True))
        require(weights == cfg.WEIGHTS, "weight files differ")
        with patch.object(depth, "HERE", HERE), patch.object(depth, "first_table", first_table):
            depth.band(pool, cfg, nodes)


if __name__ == "__main__":
    main()
