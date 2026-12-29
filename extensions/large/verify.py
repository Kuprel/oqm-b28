#!/usr/bin/env python3
"""Check the five new certificates and the first-root bounds with exact arithmetic."""

import sys
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.credit.verify import node  # noqa: E402
from extensions.scale import verify as scale  # noqa: E402
from extensions.scale.verify import matrix, require  # noqa: E402

# Parameters in the certificate use units of 2^(-44).
MATRICES = [
    (92, 6, 72, 6151251018102, 556624118),
    (104, 6, 76, 4871696055766, 826094699),
    (112, 6, 76, 4081563554810, 1126375409),
    (118, 7, 86, 3449458821557, 1110462162),
    (122, 7, 112, 3034804321099, 1042847047),
]
TARGETS = [(2255, F(63831, 500000)), (2254, F(12767, 100000)), (2215, F(16, 125)),
           (2200, F(602, 4699)), (1890, F(13, 100)), (1483, F(62, 469)), (441, F(1, 7))]


def main():
    start = node("W078")[1]
    table = [(start["eps"], -start["ch"], start["d"])]
    unit = 2**44
    require(table[0] == (F(39, 500), F(7572698431488, unit), F(1513260083, unit)), "start")
    with patch.object(scale, "HERE", HERE):
        for x, nb, levels, h0, d0 in MATRICES:
            a, h, d = scale.check_hard(f"H{x:03d}Tri", nb, levels)
            require((a, h, d) == (F(x, 1000), F(h0 + (nb-6)*d0, unit), F(d0, unit)), "data")
            if nb == 7:
                before = matrix("W110" if x == 118 else "W120")[1]
                require(-before["ch"]*10/11 - 70*(a-before["eps"])**2 > h, "seven sites")
            table.append((a, h, d))
    last = scale.check_hard("H126Tri", 7, 112)
    require(last == (F(63, 500), F(2711113152660, unit), F(1157242711, unit)), "scale126")
    left = table[0][0]

    def test(length, data, lo, hi):
        a, h, d = data
        radius = max(abs(lo-a), abs(hi-a))
        return h - (length-7)*d - length*radius**2

    for row, top in zip(table, (85, 100, 109, 116, 122, F(249, 2)), strict=True):
        right = top*F(1, 1000)
        require(test(2255, row, left, right) > 0, "uncovered interval")
        print(f"At 2255 sites the estimate at {row[0]} covers [{left}, {right}].")
        left = right
    for length, target in TARGETS:
        margin = test(length, last, left, target)
        require(margin > 0 >= test(length+1, last, left, target), "final cutoff")
        print(f"First root above {target} through {length} sites. Scalar slack {margin}.")
    require(F(6, 47) < F(6383, 50000) < TARGETS[0][1], "target")


if __name__ == "__main__":
    main()
