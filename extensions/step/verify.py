#!/usr/bin/env python3
"""Check the endpoint arithmetic from the 28-dimensional certificate."""

import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from extensions.scale.verify import check_hard, matrix, require  # noqa: E402


def main():
    a, h, d = check_hard("H126Tri", 7, 112)
    unit = 2**44
    require((a, h, d) == (F(63, 500), F(2711113152660, unit), F(1157242711, unit)),
            "wrong parameters for scale126")
    before = matrix("W120")[1]
    require(-before["ch"]*10/11 - 10*7*(a-before["eps"])**2 > h, "seven sites")
    left, right, k = F(6217, 50000), F(6383, 50000), F(1, 33000)
    radius = F(83, 50000)
    require(a-left == right-a == radius, "radius")
    require((1-right)*(1-6*right) > right**3/16 > left**3/16 > k, "short chains")

    def margin(n):
        return h - (n-7)*d - F(15, 14)*n*radius**2 - 15*k

    require(margin(2242) > 0 > margin(2243), "cutoff at coefficient 15")
    require(k * (2*(1+right)-right**2) > right**4/4, "crossing inequality")
    require(F(6, 47) < right and 1/(2+right) == F(50000, 106383) < F(47, 100), "target")
    print(f"At 2,242 sites the scalar inequality has slack {margin(2242)}.")
    print(f"Squared charge at least {k} for 1 through 2242 sites on [{left}, {right}].")
    print(f"Fourth-order threshold passed at {right}.")


if __name__ == "__main__":
    main()
