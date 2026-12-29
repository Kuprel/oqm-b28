#!/usr/bin/env python3
"""Independent exact check of the interpolation inequalities and all table cells."""
import sys
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.credit import verify as credit  # noqa: E402
from extensions.band import settings as cfg  # noqa: E402

depth, require = credit.depth, credit.require


def node(label):
    folder = {"W078": "credit", "N078": "credit", "N078Plus": "credit", "N070": "depth"}.get(label, "band")
    with patch.object(credit, "HERE", HERE.parent / folder):
        return credit.node(label)


def cover(a, b, cost):
    """A(1-t)+Bt >= cost*t*(1-t) for 0 <= t <= 1."""
    require(min(a, b) >= 0 and (a+b >= cost or (cost-a-b)**2 <= 4*a*b),
            f"insufficient margins {a}, {b} for {cost}")


def energy(a, b, settings=cfg):
    E, d, w1, w2 = settings.PROFILE
    require(a["eps"] > b["eps"] > 0 and min(E, d) >= 0, "energy parameters")

    def margins(x):
        u, w, e = x["d"], x["w"], x["eps"]
        require(min(x["E"], u) >= 0 and x["E"] + 5*u <= w-x["ch"], "boundary")
        return (w1-w-934*u, w2+799*d-w-864*u+13*e**2, w2-w-65*u+13*e**2,
                -x["ch"]-1000*u-settings.TARGET)

    scale = F(801, 800)
    prices = (1739*scale, 1669*scale+13, 870*scale+13, 1007*scale)
    for i, (x, y, rate) in enumerate(zip(margins(a), margins(b), prices, strict=True)):
        cost = rate*(a["eps"]-b["eps"])**2
        cover(x, y, cost)
        if i < 3:
            cover(x+a["E"]-E, y+b["E"]-E, cost)


def noise(a, b, nu, dn, c, plus):
    require(a["eps"] > b["eps"] > 0 and a["C"] == b["C"] > 0, "noise parameters")
    cost = a["C"]*(a["eps"]-b["eps"])**2
    shift = 5 if plus else 0
    for x in (a, b):
        require(min(x["nu"], x["delta"], x["c"]-9*x["nu"]) >= 0, "noise signs")
    cover(nu-a["nu"], nu-b["nu"], cost)
    cover(*(nu+dn+shift-x["nu"]-x["delta"] for x in (a, b)), cost)
    cover(c-a["c"], c-b["c"], 18*cost)


def tables(pool, values, folder, settings):
    data = depth.cut.read(folder / f"{settings.TABLE}.json.gz")
    weights = list(zip(*(data[k] for k in "LGTR"), strict=True))
    require(weights == settings.WEIGHTS, "weight files differ")
    require(len(data["levels"]) == settings.LEVELS, "wrong number of steps")
    tail = depth.scales.Closed(F(3, 10), 4, settings.WIDTH, settings.TAIL)
    with patch.object(credit, "cfg", settings):
        with patch.object(depth.scales, "check_first", credit.first_table), patch.object(depth.scales, "Scale", depth.InnerScale):
            low = depth.scales.check_tables(pool, data, values, 71, None, tail)
    require(low >= settings.TARGET, "insufficient margin")
    require(1-12*settings.TOP >= settings.TARGET, "tiny chains")
    require(settings.TOP**3/16 <= settings.TARGET, "cubic bound")
    print(f"The long-chain lower bound is {low}.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    labels = ("W078", "W074", "W071", "N078", "N070", "N078Plus", "N071Plus")
    with ProcessPoolExecutor(args.jobs) as pool:
        nodes, count = [], 0
        for name, (number, data) in zip(labels, pool.map(node, labels), strict=True):
            print(f"{name} passed {number} matrix tests at ε = {data['eps']}", flush=True)
            require(data["eps"] == F(int(name[1:4]), 1000), "wrong endpoint")
            nodes.append(data)
            count += number
        print(f"All {count} matrices passed.", flush=True)
        a, b, c, n, m, u, v = nodes
        energy(a, b)
        energy(b, c)
        nu, dn, c12 = cfg.NOISE
        require(n["C"] == u["C"] and min(nu, dn, c12) >= 0, "common noise scale")
        noise(n, m, nu, dn, 10*nu+2*c12, False)
        noise(u, v, *cfg.PLUS, True)
        require(n["c"] >= 71*(nu+dn), "negative tail constant")
        require(n["nu"] == nu and n["delta"] == dn and n["c"] == 10*nu+2*c12, "noise costs")
        print("Both energy intervals and both noise intervals verified.")
        E, d, w1, w2 = cfg.PROFILE
        tables(pool, n | dict(E=E, d=d, w1=w1, w2=w2), HERE, cfg)
        print(f"D_n(ε)² ≥ {cfg.TARGET} I for every n and 71/1000 ≤ ε ≤ {cfg.TOP}.")


if __name__ == "__main__":
    main()
