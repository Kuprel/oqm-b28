#!/usr/bin/env python3
"""Check the certificates using exact integer matrix tests and rational inequalities."""

import sys
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.finite.verify import depth, interval, margin, matrix, require  # noqa: E402

cut = depth.cut


def wide():
    """Reconstruct the three window inequalities and four inequalities per level."""
    c, test = cut.read(HERE / "H122A.json.gz"), cut.Tests("H122A")
    eps = F(c["u"], 4*c["q"])
    words = cut.site_words(c, 7, {cut.EMPTY: 0})
    d, count = words.states, len(c["CL"])
    require(count == 140, "number of levels")
    unit = 2**44
    ch, d0 = (F(c[key], unit) for key in ("c_hard", "d0"))
    s = cut.symmetric(c["S"][0], unit)
    p = [cut.symmetric(a, unit, 2, d) for a in c["P"][0]]
    r = [cut.symmetric(a, unit, d, 2) for a in c["Q"][0]]
    left, hard = ([cut.symmetric(a, unit) for a in c[key]] for key in ("CL", "X"))
    seven = cut.identity(2**7)
    total = cut.site_bond(8, 6, eps) + d0*cut.identity(2**8)
    total += cut.tensor(cut.BIT, s) - cut.tensor(s, cut.BIT)
    total -= words.after_bit(p[0]) + words.before_bit(r[0])
    test(total, "bulk")
    total = seven + s - words.whole(left[0])
    for k in range(6):
        total += cut.site_bond(7, k, eps)
    test(total, "left")
    total = ch*seven + cut.site_bond(7, 6, eps) + cut.site_bond(7, 7, eps) - s
    test(total - words.whole(hard[0]), "right")
    for k in range(count):
        test(words.step(p[k], r[k], cut.at(p, k+1), cut.at(r, k+1)), f"level {k}")
        test(words.close_left(left[k], r[k], cut.at(left, k+1)), f"left {k}")
        test(words.close_right(hard[k], p[k], cut.at(hard, k+1)), f"right {k}")
        test(left[k] + hard[k], f"short {k}")
    require((eps, ch, d0) == (F(61, 500), -F(2924004434567, unit), F(3254761250, unit)),
            "wrong values in eight-bit estimate")
    print(f"H122A passed {test.number} matrix tests.")
    # The seven-bit data start the estimate at N=8. Shift it to N=7.
    return {"eps": eps, "ch": ch-d0, "d": d0}


def lower(node, size, end):
    return (-node["ch"] - (size-7)*node["d"])/16 - size*(end-node["eps"])**2/15


def main():
    first, at110, at120 = (matrix(s)[1] for s in ("W072", "W110", "W120"))
    with patch.object(cut, "HERE", HERE):
        count, mid = cut.energy("W100K64", max_levels=64)
    print(f"W100K64 passed {count} matrix tests.")
    last = wide()
    require([s["eps"] for s in (first, mid, at110, at120, last)] ==
            [F(9, 125), F(1, 10), F(11, 100), F(3, 25), F(61, 500)], "centers")
    require(-at120["ch"]*10/11 - 10*7*(last["eps"]-at120["eps"])**2 > -last["ch"],
            "seven sites")
    steps = [(first, F(1, 20), F(47, 500)), (mid, F(47, 500), F(14, 125)),
             (at110, F(14, 125), F(117, 1000)), (last, F(117, 1000), F(12767, 100000))]
    for node, left, right in steps:
        interval(node, 772, left, right)
        require(min(lower(node, 755, x) for x in (left, right)) > right**3/16,
                f"cubic criterion at {node['eps']}")
    for size, end in [(772, F(12767, 100000)), (758, F(16, 125)), (673, F(13, 100)),
                      (580, F(62, 469)), (270, F(1, 7))]:
        interval(last, size, F(117, 1000), end)
        require(margin(last, size+1, end) <= 0, "exclusion can go further")
        print(f"First root exceeds {end} through {size} sites.")
    b, r = F(6383, 50000), F(12767, 100000)
    require(F(6, 47) < b < r and 1/(2+b) == F(50000, 106383) < F(47, 100), "target")
    require((1-r)*(1-6*r) > r**3/16, "short chain")
    for x in (b, r):
        require(lower(last, 756, x) < x**3/16 < lower(last, 755, x), "cubic cutoff")
        print(f"At {x} the bound for 755 sites is {lower(last, 755, x)} > {x**3/16}.")
    print(f"Cubic criterion checked for 1 through 755 sites on [1/20, {r}].")


if __name__ == "__main__":
    main()
