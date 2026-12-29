#!/usr/bin/env python3
"""Independent rational check of the matrices, the lifted weights and every table."""
import sys
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent

sys.path.insert(0, str(HERE.parents[1]))
from extensions.depth import verify as depth  # noqa: E402
from extensions.depth.verify import require  # noqa: E402

from extensions.front import settings as cfg  # noqa: E402


def first_table(table, numbers, spec):
    """Check the geometric inequality at the least possible Hamming distance."""
    e, w1, w2, d = (numbers[k] for k in ("E", "w1", "w2", "d"))
    c, nu, dn, C = (numbers[k] for k in ("c", "nu", "delta", "C"))
    require(min(e, C, d) >= 0, "bad sign")
    require(max(table[0][0], table[-1][-1]) <= 65536, "outer corners")
    for j, v in enumerate(table[-1]):
        require(F(v-65536, 131072) <= e*F(199-j, 200)-w1, "left edge")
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
        n1, d1, c1 = cfg.PLUS
        charge = (800*nu+k*dn+c)*t*t + (800*n1+k*d1+c1)*g*g
        cost = w2+d*(800-F(k+1, 2))
        for j, entry in enumerate(table[min(k//4, 199)]):
            right = F(4*j+3, 800) if j < 199 else F(1)
            bound = k*u*u*(e*(1-right)-cost) - charge
            require(F(entry-65536, 131072) <= bound, f"count {k}, column {j}")
    print(f"All 801 norms, {pairs:,} count pairs and 160,200 first-table bounds passed.", flush=True)


def changes(length, eps):
    from words import site_changes
    yield from site_changes(length, eps)
    for x in (v + (w << (length+2)) for v in range(4) for w in range(2)):
        credit = (4*(1+eps) if x & 2 else 0) + (4*eps if x & 1 else 0)
        require(credit <= 5, "negative diagonal compensation")
        yield x, x, 5-credit


def node(label):
    with patch.object(depth.cut, "HERE", HERE):
        if label.endswith("Plus"):
            with patch.object(depth.cut, "site_changes", changes):
                return depth.cut.noise(label, max_levels=79)
        if label.startswith("N"):
            return depth.cut.noise(label, max_levels=79)
        word = depth.cut.read(HERE / f"{label}.json.gz")
        with patch.object(depth.cut, "EMPTY", len(word["R"])-1):
            return depth.cut.energy(label, max_levels=64)


def profile(w, n, b):
    e, d, w1, w2 = cfg.PROFILE
    require(e == w["E"] and d == w["d"] and min(e,d) >= 0, "energy")
    require(w1 == w["w"]+934*d and w2 == w["w"]+65*d-13*cfg.TOP**2, "losses")
    require(e+5*d <= w["w"]-w["ch"], "last block")
    require(cfg.TARGET <= -w["ch"]-1000*d, "short chains")
    nu, dn, c12 = cfg.NOISE
    require(n["C"] == b["C"] and min(nu,dn,c12) >= 0, "noise scale")
    require(n["nu"] == nu and n["delta"] == dn and n["c"] <= 10*nu+2*c12, "noise cost")
    require((b["nu"], b["delta"]-5, b["c"]) == cfg.PLUS, "extra cost")
    require(10*nu+2*c12 >= 71*(nu+dn), "negative tail constant")
    return n | dict(c=10*nu+2*c12, E=e, d=d, w1=w1, w2=w2)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    labels = ("W084", "N084", "N084Plus")
    with ProcessPoolExecutor(args.jobs) as pool:
        nodes, count = [], 0
        for name, (number, data) in zip(labels, pool.map(node, labels)):
            print(f"{name} passed {number} matrix tests at ε = {data['eps']}", flush=True)
            require(data["eps"] == cfg.TOP, "wrong endpoint")
            nodes.append(data)
            count += number
        print(f"All {count} matrices passed.", flush=True)
        values = profile(*nodes)
        data = depth.cut.read(HERE / f"{cfg.TABLE}.json.gz")
        weights = list(zip(*(data[k] for k in "LGTR"), strict=True))
        require(weights == cfg.WEIGHTS, "weight files differ")
        require(len(data["levels"]) == cfg.LEVELS, "wrong number of steps")
        tail = depth.scales.Closed(F(3, 10), 4, cfg.WIDTH, cfg.TAIL)
        with patch.object(depth.scales, "check_first", first_table), patch.object(depth.scales, "Scale", depth.InnerScale):
            low = depth.scales.check_tables(pool, data, values, 71, None, tail)
        require(low >= cfg.TARGET, "insufficient margin")
        require((1-cfg.TOP)*(1-6*cfg.TOP) >= cfg.TARGET, "tiny chains")
        require(cfg.TOP**3/16 <= cfg.TARGET, "cubic bound")
        print(f"The long-chain lower bound is {low}.")
        print(f"D_n(ε)² ≥ {cfg.TARGET} I for every n at ε = {cfg.TOP}.", flush=True)


if __name__ == "__main__":
    main()
