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
from extensions.band import verify as band  # noqa: E402
from extensions.front import verify as front  # noqa: E402
from extensions.depth import verify as depth  # noqa: E402
from extensions.depth.verify import require  # noqa: E402

from extensions.peak import settings as cfg  # noqa: E402


def first_table(table, numbers, spec):
    """Check the geometric inequality at the least possible Hamming distance."""
    numbers = spec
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


def gate_changes(length, eps):
    from words import site_changes
    for x, y, weight in site_changes(length, eps):
        k = (x ^ y).bit_length() - 2
        yield x, y, weight * (F(2, 13) if x & (1 << (k-1)) else 1)


def node(label):
    if label.startswith("N084"):
        return front.node(label)
    with patch.object(depth.cut, "HERE", HERE):
        if label.startswith("G"):
            with patch.object(depth.cut, "site_changes", gate_changes):
                return depth.cut.noise(label, max_levels=79)
        if label.startswith("N") and label.endswith("Plus"):
            with patch.object(depth.cut, "site_changes", changes):
                return depth.cut.noise(label, max_levels=79)
        if label.startswith("N"):
            return depth.cut.noise(label, max_levels=79)
        word = depth.cut.read(HERE / f"{label}.json.gz")
        with patch.object(depth.cut, "EMPTY", len(word["R"])-1):
            return depth.cut.energy(label, max_levels=64)


def profile(n, b):
    e, d, w1, w2 = cfg.PROFILE
    nu, dn, c12 = cfg.NOISE
    require(n["C"] == b["C"] and min(nu,dn,c12) >= 0, "noise scale")
    require(n["nu"] == nu and n["delta"] == dn and n["c"] <= 10*nu+2*c12, "noise cost")
    require((b["nu"], b["delta"]-5, b["c"]) == cfg.PLUS, "extra cost")
    require(10*nu+2*c12 >= 71*(nu+dn), "negative tail constant")
    return n | dict(c=10*nu+2*c12, E=e, d=d, w1=w1, w2=w2)


def energy(a, b):
    """Check a quadratic on the full interval at all corners of the block estimate."""
    E, d, w1, w2 = cfg.PROFILE
    require(a["eps"] > b["eps"] > 0 and min(E, d) >= 0, "energy parameters")

    def margins(x):
        u, w, e = x["d"], x["w"], x["eps"]
        require(min(x["E"], u) >= 0 and x["E"] + 5*u <= w-x["ch"], "boundary")
        cut = w2 + refund(e)
        return (w1-w-934*u, cut+799*d-w-864*u+13*e**2, cut-w-65*u+13*e**2,
                -x["ch"]-1000*u-cfg.TARGET)

    scale = F(801, 800)
    prices = (1739*scale, 1669*scale+13, 870*scale+13, 1007*scale)
    for i, (x, y, rate) in enumerate(zip(margins(a), margins(b), prices, strict=True)):
        cost = rate*(a["eps"]-b["eps"])**2
        band.cover(x, y, cost)
        if i < 3:
            band.cover(x+a["E"]-E, y+b["E"]-E, cost)


def refund(e):
    require(e <= cfg.TOP == F(9, 100), "wrong upper endpoint")
    return F(68, 25)*(cfg.TOP-e)


def adjusted(node):
    return node | dict(delta=node["delta"]+refund(node["eps"]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    labels = ("W090", "N090", "N090Plus", "G090", "W084Plus", "N084", "N084Plus", "G084")
    with ProcessPoolExecutor(args.jobs) as pool:
        nodes, count = [], 0
        for name, (number, data) in zip(labels, pool.map(node, labels), strict=True):
            print(f"{name} passed {number} matrix tests at ε = {data['eps']}", flush=True)
            require(data["eps"] == F(int(name[1:4]), 1000), "wrong endpoint")
            nodes.append(data)
            count += number
        print(f"All {count} matrices passed.", flush=True)
        values = profile(nodes[1], nodes[2])
        energy(nodes[0], nodes[4])
        band.noise(nodes[1], adjusted(nodes[5]), values["nu"], values["delta"], values["c"], False)
        band.noise(nodes[2], adjusted(nodes[6]), *cfg.PLUS, True)
        n, d, c, scale = cfg.GATE
        gate = nodes[3]
        require((gate["nu"], gate["delta"], gate["C"]) == (n, d, scale), "wrong count costs")
        require(max(gate["c"], 71*(n+d)) <= 10*n + 2*c, "count end costs")
        gate = gate | dict(c=10*n + 2*c)
        band.noise(nodes[3], nodes[7], n, d, gate["c"], False)
        print("Energy and all three noise interpolations passed on the full interval.", flush=True)
        data = depth.cut.read(HERE / f"{cfg.TABLE}.json.gz")
        weights = list(zip(*(data[k] for k in "LGTR"), strict=True))
        require(weights == cfg.WEIGHTS, "weight files differ")
        require(len(data["levels"]) == cfg.LEVELS, "wrong number of steps")
        tail = depth.scales.Closed(F(3, 10), 4, cfg.WIDTH, cfg.TAIL)
        with patch.object(depth.scales, "check_first", first_table), patch.object(depth.scales, "Scale", depth.InnerScale):
            low = depth.scales.check_tables(pool, data, gate, 71, values, tail)
        require(low >= cfg.TARGET, "insufficient margin")
        require((1-cfg.TOP)*(1-6*cfg.TOP) >= cfg.TARGET, "tiny chains")
        require(cfg.TOP**3/16 <= cfg.TARGET, "cubic bound")
        print(f"The long-chain lower bound is {low}.")
        print(f"D_n(ε)² ≥ {cfg.TARGET} I for every n and 21/250 ≤ ε ≤ {cfg.TOP}.", flush=True)


if __name__ == "__main__":
    main()
