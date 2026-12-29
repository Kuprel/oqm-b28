#!/usr/bin/env python3
"""Recheck the three energy certificates and all finite cutoffs with integers and fractions."""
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


def matrix(name):
    if name == "W072":
        return depth.endpoint(name)
    with patch.object(depth, "HERE", HERE):
        return depth.endpoint(name)


def margin(node, size, endpoint):
    return -node["ch"] - (size-7)*node["d"] - size*(endpoint-node["eps"])**2


def interval(node, size, left, right):
    require(7 <= size and left < right and node["d"] > 0, "invalid range")
    for t in (left, right):
        require(margin(node, size, t) > 0, f"gap in coverage at {t} for {size} sites")


def check(nodes):
    first, middle, last = nodes
    require([s["eps"] for s in nodes] == [F(9, 125), F(11, 100), F(3, 25)], "wrong centers")
    # The preceding all-length proof places every positive root above 0.07106.
    interval(first, 615, F(3553, 50000), F(49, 500))
    interval(middle, 615, F(49, 500), F(61, 500))
    require(F(3, 25) < F(61, 500), "last center not covered")
    print("First root exceeds 61/500 through 615 sites.")
    for b, size in [(F(6, 47), 512), (F(12769, 100000), 512), (F(16, 125), 505),
                    (F(62, 469), 414), (F(1, 7), 230)]:
        interval(last, size, F(3, 25), b)
        require(margin(last, size+1, b) <= 0, "last step can go further")
        print(f"First root exceeds {b} through {size} sites at α = {1/(2+b)}.")
    b, a = F(6383, 50000), F(3, 25)
    require(1/(2+b) == F(50000, 106383) < F(47, 100), "coupling")
    require(a < F(6, 47) < b, "target")
    require((1-b)*(1-6*b) > b**3/16, "short chain")
    # The estimate decreases in both the site count and the parameter on [a,b].
    def lower(size):
        return (-last["ch"] - (size-7)*last["d"])/16 - size*(b-a)**2/15
    require(lower(503) < b**3/16 < lower(502), "cubic cutoff")
    print(f"Uniform lower bound at 502 sites is {lower(502)} > {b**3/16}.")
    print("Cubic criterion checked for 1 through 502 sites on [3/25, 6383/50000].")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    with ProcessPoolExecutor(args.jobs) as pool:
        names = ["W072", "W110", "W120"]
        nodes = []
        for name, (number, data) in zip(names, pool.map(matrix, names)):
            print(f"{name} passed {number} matrix tests at ε = {data['eps']}.", flush=True)
            nodes.append(data)
    check(nodes)


if __name__ == "__main__":
    main()
