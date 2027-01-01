"""Check the coverage, orbit counts and integer gaps recorded by slope.cpp and boost.cpp.

This file checks a transcript. Run the C++ calculation to certify the
underlying rows of the matrix as well.
"""
import argparse
from math import gcd
from pathlib import Path
import re


def orbits(n):
    """Burnside count for odd strings under cyclic rotations."""
    lengths = (gcd(n, k) for k in range(n))
    return sum(2**(d-1) for d in lengths if (n//d) % 2) // n


def check(file, end):
    lines = iter(file.read_text().splitlines())
    assert next(lines) == "D=4000 C=1000000 start=516 finish=696"
    total = 0
    for n in range(3, end+1):
        assert next(lines) == f"N={n} orbits={orbits(n)}"
        x, y = 516, None
        evidence = []
        while True:
            item = next(lines)
            if not item.startswith("cell "):
                break
            size, a, b, c, hi, lo, gap = map(int, item.split()[1:])
            assert size == n and a == x and (y is None or b == y)
            assert 516 <= a < 696 and a < b < c <= 850
            assert 0 < gap == 4000*(lo-hi) + 2*a*n*(c-b)*1000000
            evidence.append(gap)
            x, y = b, c
        assert evidence and x >= 696
        summary = re.fullmatch(r"N=(\d+) intervals=(\d+) proposals=(\d+) min_gap=(\d+) PASS", item)
        size, cells, iterations, least = map(int, summary.groups())
        assert size == n and cells == len(evidence) and iterations > cells and least == min(evidence)
        total += cells
    assert next(lines, None) is None
    print(f"Verified coverage, rotation counts and {total} integer gaps for N = 3 through {end}.")
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path, nargs="?", default=Path(__file__).with_name("verification.log"))
    parser.add_argument("--last", type=int, default=33)
    args = parser.parse_args()
    check(args.log, args.last)
