#!/usr/bin/env python3
"""Check the cut directly on every count pair, then every decision without packed integers."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import ceil
from unittest.mock import patch

from verifysets import HERE, cfg, check, require, twin

SIZE = 400
ENTRY = 2**17
ZERO = 2**16
UNIT = 2**32
TURN = F(6226, 10000)
scales = twin.depth.scales
sine = twin.localized.sine


def cut(table, first):
    """Use the exact right count in each cell, without the nine-knot interpolation."""
    require(cfg.ENDPOINTS[1][0] >= cfg.ENDPOINTS[0][0], "energy order")
    C = cfg.C
    e = cfg.ENDPOINTS[0][0]
    require(max(table[0][0], table[-1][-1]) <= ZERO, "outer corners")
    for j, v in enumerate(table[-1]):
        require(F(v-ZERO, ENTRY) <= e*F(399-j, SIZE)-first, "left edge")
    require(len(cfg.WEIGHTS) == 801, "missing count")
    require(all(type(v) is int and v >= 0 for row in cfg.WEIGHTS for v in row), "invalid weights")
    weights = [tuple(F(v, 2**40) for v in row) for row in cfg.WEIGHTS]
    pairs = 0
    for k, (u, g, t, r) in enumerate(weights):
        require(g <= u and u*u <= g*g+t*t and k*u**2+C*(g*g+t*t)+r**2 <= 1, f"norm at count {k}")
        for l in range(k+1, min(k+14, 801)):
            v, h, a, s = weights[l]
            gh = g*h+t*a
            require(gh >= u*v, "wrong sign of the distance coefficient")
            # The exact remainder is at least r, respectively s. Expand the
            # squared distance at overlap k using two unit vectors.
            dist = 2*(1 - (r*s + C*gh + k*u*v))
            require(dist <= gh*(l-k), f"change from {k} to {l}")
            pairs += 1

        def line(data):
            energy, slope, _, loss, nu, dn, c, n1, d1, c1 = data
            charge = (800*nu+k*dn+c)*t*t + (800*n1+k*d1+c1)*g*g
            intercept = k*u*u*(energy-loss-slope*(800-F(k+1, 2))) - charge
            return intercept, k*u*u*energy/800

        a, ax = line(cfg.ENDPOINTS[0])
        b, bx = line(cfg.ENDPOINTS[1])
        curvature = F(801, 800)*(870+800-F(k+1, 2))+13
        gap = (curvature*k*u*u + C*(818*t*t+819*g*g))/500**2
        for q, value in enumerate(table[min(k//2, 399)]):
            end = 800 if q == 399 else 2*q+1
            price = F(value-ZERO, ENTRY)
            twin.band.cover(a-end*ax-price, b-end*bx-price, gap)
    print(f"All 801 norms, {pairs:,} count pairs and 320,400 cut inequalities passed.", flush=True)


def check_step(left, old, middle, new, setting, scale):
    """Use the actual angle at the corners and the actual energy multiplier."""
    tl, sl, wl, tr, sr, wr, shift, width = setting[:8]
    require(all(type(k) is int and k >= 0 for k in setting[:8]), "invalid decision")
    require(min(wl, wr, width) > 0 and 13*1600 <= 2*shift*scale.n, "invalid width or shift")
    gamma = scale.gamma
    loss = gamma*F(1600**2, 4*width**2)
    rate = gamma*(F(5, 2)+2*loss)
    ql, qr = (TURN*F(1600, w)**2 for w in (wl, wr))
    if left:
        t, switch, w = tl, sl, wl
        result, rest = new, middle
        factor, grow = ql*(1+qr*rate), (1+ql*rate)*(1+qr*rate)
    else:
        t, switch, w = tr, sr, wr
        result, rest = list(zip(*middle)), list(zip(*old))
        factor, grow = qr, 1
    # Bound each of the two noise terms independently. Each cell of the
    # inner and outer blocks may hit its own worst count and slope.
    charges = [factor*scale.kappa(F(i+1, SIZE))*ENTRY*UNIT for i in range(SIZE)]
    high = [[ceil(cost*(loss+F(a, 2*width)**2)) for cost in charges]
            for a in range(2*width+1)]
    goal = [[ceil(UNIT*grow*(x-ZERO)) for x in row] for row in result]
    rest = [[x-ZERO for x in row] for row in rest]
    for p in range(SIZE):
        for s in range(SIZE):
            i, o = (s, p) if left else (p, s)
            lo = 2*(p+s)-switch
            lo = -lo-4 if left else lo
            u = 2*width - min(width, max(0, lo-shift))
            v = width - min(width, max(0, -lo-4-shift))
            cost = high[u][i] + high[v][o]
            corners = [(4*p, 4*s+4), (4*p+4, 4*s)]
            if left:
                z = [2*t-b-max(switch-(a+b)//2, 0) for a, b in corners]
            else:
                z = [a-2*t-max((a+b)//2-switch, 0) for a, b in corners]
            a, b = sine(w, z[0])
            c, d = sine(w, z[1])
            for weight in (UNIT*a//b, -(-UNIT*c//d)):
                debt = cost - weight*(old[p][s]-ZERO)
                for mean in {(p+s)//2, (p+s+1)//2}:
                    if any(x+debt > (UNIT-weight)*y for x, y in zip(goal[mean], rest[i])):
                        return f"left={left}, cells {p}, {s}, mean {mean}"
    return None



def verify(pool):
    gate, first = check(pool)
    data = twin.depth.cut.read(HERE / "hundred.json.gz")
    weights = list(zip(*(data[k] for k in "LGTR"), strict=True))
    require(all(row[0] == row[1] for row in weights), "unmatched cut terms")
    require(weights == cfg.WEIGHTS, "weight files differ")
    speed = F(789, 1000)
    a = 100*speed
    b = (73**2-20*186)*speed-1460
    c = 186*(speed*186-146)
    require(a > 0 and b*b < 4*a*c and speed**2 <= TURN, "angle speed")
    tables, middle = data["V"], data["W"]
    levels = len(middle)
    require(len(tables) == levels+1 and len(data["levels"]) == levels, "wrong table count")
    for table in [*tables, *middle]:
        require([len(row) for row in table] == [SIZE]*SIZE, "wrong shape")
        require(all(type(x) is int and 0 <= x < ENTRY for row in table for x in row), "bad entry")

    require(levels == 20, "level count")
    cut(tables[0], first)
    tasks = []
    for j, setting in enumerate(data["levels"]):
        require(tuple(setting[:8]) == cfg.CHOICES[j], "decision constants")
        scale = twin.depth.InnerScale(gate, 71, j)
        for left in (False, True):
            task = pool.submit(check_step, left, tables[j], middle[j], tables[j+1], setting, scale)
            tasks.append((j, left, task))
    for j, left, task in tasks:
        problem = task.result()
        require(problem is None, f"level {j}, {problem}")
        if left:
            print(f"Doubling {j+1} passed on both sides.", flush=True)
    tail = scales.Closed(F(3, 10), 4, cfg.WIDTH, cfg.TAIL)
    with patch.object(scales, "Scale", twin.depth.InnerScale), patch.object(scales, "CELLS", SIZE):
        low = scales.check_closed(tables[-1], gate, 71, tail, F(data["closed"], ENTRY), levels)
    require(twin.depth.InnerScale(gate, 71, levels).kappa(1) <= cfg.KAPPA, "tail cost")
    require(low >= F(1, 4200), "long-chain bound")
    require((1-F(1,10))*(1-6*F(1,10)) >= F(1, 4200), "tiny chains")
    print(f"The lower bound for long chains is {low}.")
    print("D_n(ε)² ≥ I/4200 for every n and 49/500 ≤ ε ≤ 1/10.", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    with ProcessPoolExecutor(args.jobs) as pool:
        verify(pool)
