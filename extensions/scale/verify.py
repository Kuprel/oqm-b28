#!/usr/bin/env python3
"""Check the certificates using exact integer matrix tests and rational inequalities."""

import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.finite.verify import depth, matrix, require  # noqa: E402

cut = depth.cut


def check_hard(name, nb, levels):
    """Reconstruct the three window inequalities and four inequalities per level."""
    c, test = cut.read(HERE / f"{name}.json.gz"), cut.Tests(name)
    eps = F(c["u"], 4*c["q"])
    words = cut.site_words(c, nb, {len(c["R"])-1: 0})
    d, count = words.states, len(c["CL"])
    require(count == levels, "number of levels")
    unit = 2**44
    ch, d0 = (F(c[key], unit) for key in ("c_hard", "d0"))
    s = cut.symmetric(c["S"][0], unit)
    p = [cut.symmetric(a, unit, 2, d) for a in c["P"][0]]
    r = [cut.symmetric(a, unit, d, 2) for a in c["Q"][0]]
    left, hard = ([cut.symmetric(a, unit) for a in c[key]] for key in ("CL", "X"))
    identity = cut.identity(2**nb)
    total = cut.site_bond(nb+1, nb-1, eps) + d0*cut.identity(2**(nb+1))
    total += cut.tensor(cut.BIT, s) - cut.tensor(s, cut.BIT)
    total -= words.after_bit(p[0]) + words.before_bit(r[0])
    test(total, "bulk")
    total = identity + s - words.whole(left[0])
    for k in range(nb-1):
        total += cut.site_bond(nb, k, eps)
    test(total, "left")
    total = ch*identity + cut.site_bond(nb, nb-1, eps) + cut.site_bond(nb, nb, eps) - s
    test(total - words.whole(hard[0]), "right")
    for k in range(count):
        test(words.step(p[k], r[k], cut.at(p, k+1), cut.at(r, k+1)), f"level {k}")
        test(words.close_left(left[k], r[k], cut.at(left, k+1)), f"left {k}")
        test(words.close_right(hard[k], p[k], cut.at(hard, k+1)), f"right {k}")
        test(left[k] + hard[k], f"short {k}")
    print(f"{name} passed {test.number} matrix tests.")
    return eps, -ch + (nb-6)*d0, d0


def main():
    a, h, d = check_hard("H126Tri", 7, 112)
    unit = 2**44
    require((a, h, d) == (F(63, 500), F(2711113152660, unit), F(1157242711, unit)),
            "wrong parameters for scale126")
    # The hard endpoint starts at N = 8. Use the older bound for N = 7.
    before = matrix("W120")[1]
    require(-before["ch"]*10/11 - 10*7*(a-before["eps"])**2 > h, "seven sites")
    left, right = F(6217, 50000), F(6383, 50000)
    radius = F(83, 50000)
    require(a-left == right-a == radius, "radius")
    require((1-right)*(1-6*right) > right**3/16, "short chains")

    def margin(n):
        return h - (n-7)*d - F(8, 7)*n*radius**2 - right**3/2

    require(margin(2227) > 0 > margin(2228), "cubic cutoff")
    require(F(6, 47) < right and 1/(2+right) == F(50000, 106383) < F(47, 100), "target")
    print(f"At 2,227 sites the scalar inequality has slack {margin(2227)}.")
    print(f"Cubic criterion checked for 1 through 2227 sites on [{left}, {right}].")


if __name__ == "__main__":
    main()
