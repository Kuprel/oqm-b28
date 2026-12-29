#!/usr/bin/env python3
"""Verify the additional interval using only the standard library and the paper's checker."""

import sys
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from checks.cut import verify as cut  # noqa: E402

TOP = Fraction(8, 125)
TARGET = Fraction(1827, 409600)
TAIL = cut.Closed(Fraction(3, 10), 4, Fraction(1, 1040), Fraction(1, 200))


def endpoint(name):
    # Each worker may be reused for an old endpoint after checking a new one.
    original = cut.HERE
    try:
        if name.endswith("064"):
            cut.HERE = HERE
        return (cut.energy if name.startswith("W") else cut.noise)(name)
    finally:
        cut.HERE = original


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    labels = ["W064", "W062", "N064", "N062"]
    with ProcessPoolExecutor(args.jobs) as pool:
        count, constants = 0, []
        for name, (number, data) in zip(labels, pool.map(endpoint, labels)):
            print(f"{name} passed {number} matrix tests at ε = {data['eps']}", flush=True)
            count += number
            constants.append(data)
        for group in (constants[:2], constants[2:]):
            cut.require([v["eps"] for v in group] == [TOP, cut.TOP], "wrong interval")
        # Charge the full table bound on chains with 6 through 1000 bits.
        with patch.object(cut, "TARGET", TARGET):
            params = cut.join_energy(constants[:2]) | cut.join_noise(constants[2:])
        print(f"Interpolation covers {cut.TOP} ≤ ε ≤ {TOP}.", flush=True)
        data = cut.read(HERE / "tables.json.gz")
        cut.require(len(data["levels"]) == 12, "expected twelve steps")
        low = cut.check_tables(pool, data, params, cut.BETWEEN, cut.FIRST, TAIL)
    cut.require(low >= TARGET, "insufficient margin")
    cut.require(1 - 12 * TOP >= TARGET, "tiny chains")
    cut.require(TOP**2 / 4 < TARGET, "Theorem A")
    print(f"{count} matrices passed. The long-chain lower bound is {low}.")
    print(f"D_n(ε)² ≥ {TARGET} I for every n and {cut.TOP} ≤ ε ≤ {TOP}.")


if __name__ == "__main__":
    main()
