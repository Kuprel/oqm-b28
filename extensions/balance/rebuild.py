#!/usr/bin/env python3
"""Rebuild the first count table and all twenty doublings with exact arithmetic."""
import gzip
import json
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
from settings import C, ENDPOINTS, GATE, CHOICES, FACTORS, WEIGHTS, SIZE, STRIDE, FRACTION

HERE = Path(__file__).resolve().parent
DEN = 2**40


def minimum(a, b, k):
    """Minimum on [0,1] of (1-t)*a + t*b - k*t*(1-t), for k nonnegative."""
    if b-a >= k:
        return a
    if a-b >= k:
        return b
    return a - (k+a-b)**2/(4*k)


def restricted(a, b, bend):
    z = FRACTION
    c = z*a + (1-z)*b - z*(1-z)*bend
    return minimum(c, b, z*z*bend)


def base():
    table = [[104857]*SIZE for _ in range(SIZE)]
    prices = []
    for i, (u, g, z, _) in enumerate(WEIGHTS):
        a, b, c = (F(x*x, DEN**2) for x in (u, g, z))

        def value(p, k):
            e, d, _, w, nu, delta, cost, nu1, delta1, cost1 = p
            cut = i*a*(e*(1-F(k, 800))-w-d*(800-F(i+1, 2)))
            return cut - (800*nu1+i*delta1+cost1)*b - (800*nu+i*delta+cost)*c

        bend = (i*a*(F(801, 800)*(870+800-F(i+1, 2))+13) + C*(819*b+818*c))/1000**2
        knots = [DEN+floor(DEN*restricted(value(ENDPOINTS[0], k), value(ENDPOINTS[1], k), bend))
                 for k in range(0, 801, STRIDE)]
        prices.append(knots)
        row = table[min(i, SIZE-1)]
        for q in range(SIZE):
            k = q if q < SIZE-1 else 800
            j = min(k//STRIDE, len(knots)-2)
            b0 = k-STRIDE*j
            m = ((STRIDE-b0)*knots[j]+b0*knots[j+1])//STRIDE
            row[q] = min(row[q], 65536+(m-DEN)//2**23)

    z = FRACTION
    a, b = ENDPOINTS
    e = z*a[0] + (1-z)*b[0]
    c = F(1739*801, 800*1000**2)
    first = max(z*a[2] + (1-z)*b[2] + c*z*(1-z), b[2]) + c*z*z/4
    v1, v3 = ceil(e*DEN/SIZE), floor((e*F(SIZE-1, SIZE)-first)*DEN)
    for q in range(SIZE):
        table[-1][q] = min(table[-1][q], 65536+(v3-q*v1)//2**23)
    u, g, z, r = map(list, zip(*WEIGHTS))
    return dict(L=u, G=g, T=z, R=r, knots=prices, v=[v1, v3], V=[table], W=[], levels=[])


def charges(noise, j, width, left, right):
    nu, delta, end, scale = noise
    blocks = 2**j
    length = 800*blocks
    rho = F(13, length**2)
    gamma = rho*scale
    k0 = rho*(length*(nu+delta/800) + 71*(blocks-1)*(nu+delta) + end)
    k1 = rho*length*delta/800
    error = gamma*F(3200**2, 4*width**2)
    rate = gamma*(F(5, 2)+2*error)
    xl, xr = (F(6226, 10000)*F(3200, w)**2 for w in (left, right))

    def pay(q, base):
        terms = [base+2*q*error*k0, q*error*k1, q*k0/(2*width)**2, q*k1/(2*width)**2]
        return [ceil(z*2**60) for z in terms]

    factor = FACTORS[j]
    if factor*(1+xl*rate)*(1+xr*rate) > FACTORS[j+1]:
        raise ValueError('scale increase too small')
    return pay(factor*xr, 0) + pay(factor*(1+xr*rate)*xl, 0)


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
    return weight(w, z), min(4096, weight(w, z+4)+1), 1 + amount//2**43


from functools import lru_cache


@lru_cache(None)
def lookup():
    import ctypes
    import subprocess
    import tempfile
    with tempfile.TemporaryDirectory() as folder:
        library = Path(folder) / "steps.so"
        subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "-shared", "-fPIC", str(HERE / "steps.cpp"),
                        "-o", str(library)], check=True)
        return ctypes.CDLL(str(library))


def side(old, other, left, params):
    """Integer recurrence. Each thread uses one call, with no shared writes."""
    import ctypes
    import numpy as np
    lib = lookup()
    matrix = np.ctypeslib.ndpointer(dtype=np.int32, flags='C_CONTIGUOUS')
    lib.step.argtypes = [matrix, matrix, matrix, matrix, ctypes.c_bool] + [ctypes.c_int64]*9
    lib.step.restype = None
    output = np.empty((SIZE, SIZE), dtype=np.int32)
    w = params[2]
    weights = np.array([weight(w, x) for x in range(2*w+1)], np.int32)
    lib.step(np.ascontiguousarray(old, np.int32), np.ascontiguousarray(other, np.int32),
             output, weights, left, *params)
    return output.tolist()


def tables():
    data = base()
    noise = GATE
    for j, choice in enumerate(CHOICES):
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
        ((v - 65536)*FACTORS[-1].denominator*160000 +
         FACTORS[-1].numerator*131072*(max(239-i, 0)**2 + max(j-240, 0)**2)) //
        (FACTORS[-1].numerator*160000)
        for i, row in enumerate(data["V"][-1]) for j, v in enumerate(row)
    )
    return data


if __name__ == "__main__":
    with gzip.open(HERE / "balance.json.gz", "rt") as f:
        if tables() != json.load(f):
            raise SystemExit("Reconstructed tables differ.")
    print("Reproduced all 26,240,000 entries, the knots, rounded costs and final fit.")
