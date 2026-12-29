#!/usr/bin/env python3
"""Check the new 192-level certificate and the first-root bounds with exact arithmetic."""

import sys
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.credit.verify import node  # noqa: E402
from extensions.scale import verify as scale  # noqa: E402
from extensions.scale.verify import matrix, require  # noqa: E402

from extensions.large import verify as large  # noqa: E402

TARGETS = [
    (2662, F(255321, 2000000)),
    (2661, F(63833, 500000)),
    (2660, F(12767, 100000)),
    (2605, F(16, 125)),
    (2584, F(602, 4699)),
    (2161, F(13, 100)),
    (1639, F(62, 469)),
    (449, F(1, 7)),
]


def main():
    start = node("W078")[1]
    table = [(start["eps"], -start["ch"], start["d"])]
    unit = 2**44
    require(table[0] == (F(39, 500), F(7572698431488, unit), F(1513260083, unit)), "start")
    with patch.object(scale, "HERE", large.HERE):
        for x, nb, levels, h0, d0 in large.MATRICES:
            a, h, d = scale.check_hard(f"H{x:03d}Tri", nb, levels)
            require((a, h, d) == (F(x, 1000), F(h0 + (nb-6)*d0, unit), F(d0, unit)), "data")
            if nb == 7:
                before = matrix("W110" if x == 118 else "W120")[1]
                require(-before["ch"]*10/11 - 70*(a-before["eps"])**2 > h, "seven sites")
            table.append((a, h, d))
    with patch.object(scale, "HERE", HERE):
        last = scale.check_hard("H126Wide", 8, 192)
    require(last == (F(63, 500), F(2669042268556, unit), F(956616302, unit)), "nine126")
    with patch.object(scale, "HERE", scale.HERE):
        small = scale.check_hard("H126Tri", 7, 112)
    for j in (0, 1):
        require(small[0] == last[0] and small[1] - j*small[2] >= last[1] - j*last[2], "short chain")
    left = table[0][0]

    def test(length, data, lo, hi):
        a, h, d = data
        radius = max(abs(lo-a), abs(hi-a))
        return h - (length-7)*d - length*radius**2

    for row, top in zip(table, (85, 100, 109, 115, F(241, 2), F(12437, 100)), strict=True):
        right = top*F(1, 1000)
        require(test(2662, row, left, right) > 0, "uncovered interval")
        print(f"At 2662 sites the estimate at {row[0]} covers [{left}, {right}].")
        left = right
    for length, target in TARGETS:
        margin = test(length, last, left, target)
        require(margin > 0 >= test(length+1, last, left, target), "final cutoff")
        print(f"First root above {target} through {length} sites. Scalar slack {margin}.")
    e = F(6383, 50000)
    require(e**4/4 < (2*(1+e)-e*e)/33000, "quartic tail criterion")
    require(F(6, 47) < F(6383, 50000) < TARGETS[0][1], "target")


if __name__ == "__main__":
    main()
