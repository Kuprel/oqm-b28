#!/usr/bin/env python3
"""Check the hard end inequality, finite exclusion and charge square with exact arithmetic."""

import sys
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.finite.verify import depth, interval, margin, matrix, require  # noqa: E402


def main():
    # Use the two certificates in bridge615.
    first, middle = (matrix(s)[1] for s in ("W072", "W110"))
    interval(first, 615, F(3553, 50000), F(49, 500))
    interval(middle, 615, F(49, 500), F(61, 500))
    with patch.object(depth.cut, "HERE", HERE):
        number, node = depth.cut.energy("W120K128", max_levels=128)
    print(f"W120K128 passed {number} matrix tests.")
    a, b = F(3, 25), F(6383, 50000)
    require(node["eps"] == a < F(61, 500), "center not covered")
    require(-node["ch"] == F(1623583769501, 8796093022208), "hard end")
    require(node["d"] == F(4935499839, 17592186044416), "slope")
    for size, end in [(549, F(12769, 100000)), (541, F(16, 125)), (490, F(13, 100)),
                      (434, F(62, 469)), (232, F(1, 7))]:
        interval(node, size, a, end)
        require(margin(node, size+1, end) <= 0, "exclusion can go further")
        print(f"First root exceeds {end} through {size} sites.")
    require(a < F(6, 47) < b < F(12769, 100000), "target")
    require(1/(2+b) == F(50000, 106383) < F(47, 100), "coupling")
    require((1-b)*(1-6*b) > b**3/16, "short chain")

    def lower(size):
        return (-node["ch"] - (size-7)*node["d"])/16 - size*(b-a)**2/15

    require(lower(538) < b**3/16 < lower(537), "cubic cutoff")
    print(f"Lower bound at 537 sites is {lower(537)} > {b**3/16}.")
    print(f"Cubic criterion checked for 1 through 537 sites on [{a}, {b}].")


if __name__ == "__main__":
    main()
