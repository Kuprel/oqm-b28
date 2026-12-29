#!/usr/bin/env python3
"""Verify the longer word inequalities, interpolation, all cells and the infinite tail."""

import sys
from argparse import ArgumentParser
from importlib import import_module
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.count import verify as prior  # noqa: E402
from extensions.count.verify import cut, scales, between, require  # noqa: E402


def endpoint(name):
    if name.endswith(("062", "066", "068")):
        return prior.endpoint(name)
    with patch.object(cut, "HERE", HERE):
        if name.startswith("W"):
            return cut.energy(name, max_levels=64)
        return cut.noise(name, max_levels=79)


def interpolate(a, b, e):
    if e in (a["eps"], b["eps"]):
        return a if e == a["eps"] else b
    t = (e-a["eps"])/(b["eps"]-a["eps"])
    require(0 < t < 1, "outside interpolation range")
    y = {k: x + t*(b[k]-x) for k, x in a.items()}
    error = (e-a["eps"])*(b["eps"]-e)
    if "w" in y:
        # Five sites at the start, plus the sum of the 800 ramp weights.
        loss = error*F(801, 800)
        y["d"] += loss
        y["w"] += 805*loss
        y["ch"] += 7*loss
    else:
        require(a["C"] == b["C"], "different energy penalties")
        y["nu"] += error*y["C"]
        y["c"] += 18*error*y["C"]
    return y


def energy_pair(a, b, cfg):
    energy, d, w1, w2 = cfg.PROFILE
    require(a["eps"] > b["eps"], "energy order")
    for n in (a, b):
        require(min(n["E"], n["d"]) >= 0, "invalid sign")
        require(n["w"] >= n["ch"]+n["E"]+5*n["d"]+12*n["eps"]**2, "last block")

    def values(n):
        yield -n["ch"]-1000*n["d"]-cfg.TARGET, 1007, 0
        for t in (0, 1):
            diff = (n["E"] - energy)*t
            yield diff+w1-n["w"]-934*n["d"], 1739, 0
            for j in (0, 799):
                base = n["w"]+(65+j)*n["d"]-12*n["eps"]**2
                yield diff+w2+j*d-base, 870+j, 12

    for (x, bonds, extra), (y, _, _) in zip(values(a), values(b)):
        loss = (bonds*F(801, 800) + extra)*(a["eps"] - b["eps"])**2
        require(between(x, y, loss), f"interpolation at {bonds} bonds")
    return dict(E=energy, d=d, w1=w1, w2=w2)


class InnerScale(scales.Scale):
    def kappa(self, a):
        nu, delta = self.numbers["nu"], self.numbers["delta"]
        gaps = self.n//800 - 1
        cost = self.n*(nu+delta*a) + self.between*gaps*(nu+delta) + self.numbers["c"]
        return 13*cost/self.n**2


def first_table(table, numbers, spec):
    """Check both envelopes and all first-table entries before dyadic rounding."""
    name, packed = spec
    cfg = import_module(name)
    e, w1, w2, d = (numbers[k] for k in ("E", "w1", "w2", "d"))
    c, nu, dn, C = (numbers[k] for k in ("c", "nu", "delta", "C"))
    l, x0, h, mu, L = cfg.SLOPE, cfg.ORIGIN, cfg.HIGH, cfg.RATE, cfg.LIP
    rho = F(13, 800**2)
    require(min(e, d, l, x0, h, mu, L) >= 0 and l*h <= 1+x0*(x0+l*h), "bad ramp")
    require(len(packed) == 801, "missing count")
    require(all(type(i) is int for i in packed), "nonintegral dyadic numerator")
    u = [F(i, 2**24) for i in packed]
    require(all(0 <= v <= 1 for v in u), "invalid weight")
    require(all(abs(a-b) <= L/800 for a, b in zip(u, u[1:])), "slope limit")
    m = F(5, 3)*l
    length1, length2 = 2*l*l/(1+x0**2)**2, 4*L*L
    factor = 1 + rho*C*m**2*(1+rho*C*length1) + C*mu*(1+rho*C*length2)
    remainder = rho*(rho*C*m**2*length1+C*mu*length2)
    require(max(table[0][0], table[-1][-1]) <= 65536, "outer corners")
    for j, v in enumerate(table[-1]):
        require(F(v-65536, 131072) <= e*F(199-j, 200)-w1, "left edge")
        right = F(4*j+3, 800) if j < 199 else F(1)
        require(F(801, 800)*F(199-j, 200) <= 1-right, "right grid")
    for k, v in enumerate(u):
        x = x0 + l*min(h, F(k, 800))
        s = 2*(x-x0)*(1+x0*x)/((1+x*x)*(1+x0*x0))
        pay = mu*((1-v*v)/(1+v*v))**2
        require(s*s <= k*pay, f"payment at count {k}")
        require((4*l*l-m*m)*(4*k+13) <= pay*(800*(1+x*x))**2,
                f"normalization correction at count {k}")
        noise = (800*nu+k*dn+c)*(rho*(m/(1+x*x))**2+pay+remainder)
        cost = w2+d*(800-F(k+1, 2))
        for j, value in enumerate(table[min(k//4, 199)]):
            bound = s*s*(e*F(801, 800)*F(199-j, 200)-cost) - noise
            require(factor*F(value-65536, 131072) <= bound, f"count {k}, column {j}")


def band(pool, cfg, nodes):
    def endpoints(kind):
        a, b = [nodes[kind+label] for label in cfg.INPUTS[kind]]
        return [interpolate(a, b, t) for t in (cfg.TOP, cfg.LOW)]

    p = energy_pair(*endpoints("W"), cfg) | prior.noise_pair(*endpoints("N"), cfg)
    require(p["c"] >= 71*(p["nu"]+p["delta"]), "negative constant for the tail")
    print(f"Interpolation covers {cfg.LOW} ≤ ε ≤ {cfg.TOP}.", flush=True)
    data = cut.read(HERE / f"{cfg.TABLE}.json.gz")
    require(len(data["levels"]) == cfg.LEVELS, "wrong number of steps")
    tail = scales.Closed(F(3, 10), 4, cfg.WIDTH, cfg.TAIL)
    with patch.object(scales, "check_first", first_table), patch.object(scales, "Scale", InnerScale):
        low = scales.check_tables(pool, data, p, 71, (cfg.__name__, data["L"]), tail)
    require(low >= cfg.TARGET, "insufficient margin")
    require(1-12*cfg.TOP >= cfg.TARGET, "tiny chains")
    require(cfg.TOP**3/16 <= cfg.TARGET, "cubic bound")
    print(f"The long-chain lower bound is {low}.")
    print(f"D_n(ε)² ≥ {cfg.TARGET} I for every n and {cfg.LOW} ≤ ε ≤ {cfg.TOP}.", flush=True)


def main():
    from extensions.depth.bands import profiles, inputs
    bands = profiles()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    labels = inputs(bands)
    with ProcessPoolExecutor(args.jobs) as pool:
        count, nodes = 0, {}
        for name, (number, data) in zip(labels, pool.map(endpoint, labels)):
            print(f"{name} passed {number} matrix tests at ε = {data['eps']}", flush=True)
            require(data["eps"] == F(int(name[1:]), 1000), "wrong endpoint")
            count += number
            nodes[name] = data
        print(f"All {count} matrices passed.", flush=True)
        top = F(17, 250)
        for cfg in bands:
            require(cfg.LOW == top, "gap between intervals")
            band(pool, cfg, nodes)
            top = cfg.TOP


if __name__ == "__main__":
    main()
