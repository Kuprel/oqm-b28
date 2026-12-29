#!/usr/bin/env python3
"""Independent check of the count bound using integer matrices and rational arithmetic."""

import sys
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from checks.cut import verify as cut  # noqa: E402
import scales  # noqa: E402
from exact import require, between  # noqa: E402
from extensions.count import settings, reach  # noqa: E402


def endpoint(name):
    if name.endswith(("066", "068")):
        with patch.object(cut, "HERE", HERE):
            return (cut.energy if name.startswith("W") else cut.noise)(name)
    return (cut.energy if name.startswith("W") else cut.noise)(name)


def energy_pair(a, b, cfg):
    """Test the common profile at both ends of the cut and at both contents."""
    energy, d, w1, w2 = cfg.PROFILE
    require(a["eps"] > b["eps"], "energy order")
    for n in a, b:
        require(min(n["E"], n["d"]) >= 0, "invalid sign")
        require(n["w"] >= n["ch"]+n["E"]+5*n["d"]+12*n["eps"]**2, "last block")

    def values(n):
        yield -n["ch"]-1000*n["d"]-cfg.TARGET, 1007, 0
        for t in (0, 1):
            diff = (n["E"] - energy)*t
            yield diff+w1-n["w"]-886*n["d"], 1691, 0
            for j in (0, 799):
                base = n["w"]+(41+j)*n["d"]-12*n["eps"]**2
                yield diff+w2+j*d-base, 846+j, 12

    for (x, bonds, extra), (y, _, _) in zip(values(a), values(b)):
        loss = (bonds*F(801, 800) + extra)*(a["eps"] - b["eps"])**2
        require(between(x, y, loss), f"interpolation at {bonds} bonds")
    return dict(E=energy, d=d, w1=w1, w2=w2)


def first_table(table, numbers, spec):
    """Evaluate the unrounded inequality at every count and right cell, bypassing A and B."""
    second, packed = spec
    cfg = reach if second else settings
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
    length1, length2 = 2*l*l, 4*L*L
    factor = 1 + rho*C*(2*l)**2*(1+rho*C*length1) + C*mu*(1+rho*C*length2)
    remainder = rho*(rho*C*(2*l)**2*length1+C*mu*length2)
    require(max(table[0][0], table[-1][-1]) <= 65536, "outer corners")
    for j, v in enumerate(table[-1]):
        require(F(v-65536, 131072) <= e*F(199-j, 200)-w1, "left edge")
    for k, v in enumerate(u):
        x = x0 + l*min(h, F(k, 800))
        s = 2*(x-x0)*(1+x0*x)/((1+x*x)*(1+x0*x0))
        pay = mu*((1-v*v)/(1+v*v))**2
        require(s*s <= k*pay, f"payment at count {k}")
        noise = (800*nu+k*dn+c)*(rho*(2*l/(1+x*x))**2+pay+remainder)
        cost = w2+d*(800-F(k+1, 2))
        for j, value in enumerate(table[min(k//4, 199)]):
            bound = s*s*(e*F(199-j, 200)-cost) - noise
            require(factor*F(value-65536, 131072) <= bound, f"count {k}, column {j}")


def noise_pair(a, b, cfg):
    if cfg is settings:
        return cut.join_noise([a, b])
    nu, delta, c12 = cfg.NOISE
    common = dict(nu=nu, delta=delta, c=10*nu+2*c12, C=a["C"])
    require(a["C"] == b["C"] and min(nu, delta, c12) >= 0, "noise constants")
    for key, bonds in [("nu", 1), ("sum", 1), ("c", 18)]:
        def value(n):
            return n["nu"] + n["delta"] if key == "sum" else n[key]

        loss = bonds*a["C"]*(a["eps"] - b["eps"])**2
        require(between(value(common)-value(a), value(common)-value(b), loss), f"noise {key}")
    return common


def band(pool, cfg, w, n):
    lo = cut.TOP if cfg is settings else settings.TOP
    require([v["eps"] for v in w] == [cfg.TOP, lo] == [v["eps"] for v in n], "wrong interval")
    params = energy_pair(*w, cfg) | noise_pair(*n, cfg)
    print(f"Interpolation covers {lo} ≤ ε ≤ {cfg.TOP}.", flush=True)
    data = cut.read(HERE / f"{cfg.TABLE}.json.gz")
    require(len(data["levels"]) == cfg.LEVELS, "wrong number of steps")
    tail = scales.Closed(F(3, 10), 4, cfg.WIDTH, cfg.TAIL)
    with patch.object(scales, "check_first", first_table):
        spec = (cfg is reach, data["L"])
        low = scales.check_tables(pool, data, params, cut.BETWEEN, spec, tail)
    require(low >= cfg.TARGET, "insufficient margin")
    require(1-12*cfg.TOP >= cfg.TARGET, "tiny chains")
    if cfg is settings:
        require(cfg.TOP**2/4 < cfg.TARGET, "Theorem A")
    else:
        require(cfg.TOP**3/16 <= cfg.TARGET, "cubic bound")
    print(f"The long-chain lower bound is {low}.")
    print(f"D_n(ε)² ≥ {cfg.TARGET} I for every n and {lo} ≤ ε ≤ {cfg.TOP}.", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    tags = ["062", "066", "068"]
    labels = [k+tag for tag in tags for k in "WN"]
    with ProcessPoolExecutor(args.jobs) as pool:
        count, constants = 0, {}
        for name, (number, data) in zip(labels, pool.map(endpoint, labels)):
            print(f"{name} passed {number} matrix tests at ε = {data['eps']}", flush=True)
            count += number
            constants[name] = data
        print(f"All {count} matrices passed.", flush=True)
        for tag, eps in zip(tags, (cut.TOP, F(33, 500), F(17, 250))):
            require(all(constants[k+tag]["eps"] == eps for k in "WN"), "wrong endpoint")
        band(pool, settings, *[(constants[k+"066"], constants[k+"062"]) for k in "WN"])
        band(pool, reach, *[(constants[k+"068"], constants[k+"066"]) for k in "WN"])


if __name__ == "__main__":
    main()
