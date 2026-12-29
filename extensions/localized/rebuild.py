#!/usr/bin/env python3
"""Rebuild the cut and doubling tables from rational data, rounding every charge upward."""
import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.credit import rebuild as credit  # noqa: E402

SIZE = 200


def charges(noise, j, width, left, right):
    nu, delta, end, scale = noise
    blocks = 2**j
    length = 800*blocks
    rho = F(13, length**2)
    gamma = rho*scale
    k0 = rho*(length*(nu+delta/200) + 71*(blocks-1)*(nu+delta) + end)
    k1 = rho*length*delta/200
    error = gamma*F(800**2, 4*width**2)
    rate = gamma*(F(5, 2)+2*error)
    xl, xr = (F(6226, 10000)*F(800, w)**2 for w in (left, right))

    def pay(q, base):
        terms = [base+2*q*error*k0, q*error*k1, q*k0/(2*width)**2, q*k1/(2*width)**2]
        return [ceil(z*2**37) for z in terms]

    return pay(xr, 0) + pay((1+xr*rate)*xl, ((1+xl*rate)*(1+xr*rate)-1)/10)


def weight(w, x):
    s = max(0, min(x, 2*w))
    a, b = 186*w*w-10*s*s, 73*w*s
    return 16384*(a*b)**2 // (a*a+b*b)**2


def cell(left, t, switch, w, shift, width, c, d, e, f, p, s):
    center = 2*(p+s)+2
    if left:
        z = w + 2*t - 4*s - 4 - max(switch-center, 0)
        i, o, distance = s, p, switch-center
    else:
        z = w + 4*p - 2*t - max(center-switch, 0)
        i, o, distance = p, s, center-switch
    u = 2*width - min(width, max(0, distance-2-shift))
    v = width - min(width, max(0, -distance-2-shift))
    amount = c + d*(i+o) + u*u*(e+f*i) + v*v*(e+f*o)
    return weight(w, z), min(4096, weight(w, z+4)+1), 1 + amount//2**20


def side(old, other, left, params):
    result = [[10**9]*SIZE for _ in range(SIZE)]
    for p in range(SIZE):
        for s in range(SIZE):
            lo, hi, cost = cell(left, *params, p, s)
            row, value = other[s if left else p], old[p][s]
            for m in range((p+s)//2, (p+s+1)//2 + 1):
                out = result[m]
                for k, v in enumerate(row):
                    bound = v + (value-v)*(lo if value >= v else hi) // 4096 - cost
                    if bound < out[k]:
                        out[k] = bound
    return result


def tables(cfg):
    nu, delta, c12 = cfg.NOISE
    data = credit.base(cfg.PROFILE, (nu, delta, 10*nu+2*c12, F(419068087026104, 2**44)), cfg)
    nu, delta, c12, scale = cfg.GATE
    noise = nu, delta, 10*nu+2*c12, scale
    for j, choice in enumerate(cfg.CHOICES):
        tl, sl, wl, tr, sr, wr, shift, width = choice
        costs = charges(noise, j, width, wl, wr)
        old = data["V"][-1]
        columns = side(old, list(zip(*old)), False, (tr, sr, wr, shift, width, *costs[:4]))
        middle = [list(row) for row in zip(*columns)]
        new = side(old, middle, True, (tl, sl, wl, shift, width, *costs[4:]))
        data["W"].append(middle)
        data["V"].append([[min(v, 78643) for v in row] for row in new])
        data["levels"].append([*choice, *costs])
    data["closed"] = min(
        v - 65536 + 131072*(max(59-i, 0)**2 + max(j-60, 0)**2)//10000
        for i, row in enumerate(data["V"][-1]) for j, v in enumerate(row)
    )
    return data


if __name__ == "__main__":
    from extensions.localized import settings
    import gzip
    import json

    with gzip.open(HERE / (settings.TABLE+".json.gz"), "rt") as file:
        if tables(settings) != json.load(file):
            raise SystemExit("Reconstructed tables differ.")
    print("Reproduced all 1,640,000 entries, rounding constants and the final fit.")
