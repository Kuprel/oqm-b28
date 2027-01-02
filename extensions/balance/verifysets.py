"""Replay the matrix inequalities independently and check the endpoint coefficients."""
import sys
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

import settings as cfg

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.twin import verify as twin  # noqa: E402
from extensions.depth.verify import require  # noqa: E402

NODES = ("W101", "N101", "Y101", "G0101")
PRIOR = ("W100", "N100", "Y100", "G0100")


def node(name):
    folder = HERE if name in NODES or name == "G0100" else twin.HERE.parent / "hundred"
    if name.startswith("Y"):
        return twin.operators.noise(name, folder=folder)
    if name.startswith("W"):
        return twin.energy.energy(name, folder=folder)
    with patch.object(twin.peak, "HERE", folder):
        return twin.peak.node(name)


def profile(w, n, y, g, eps):
    require(all(a["eps"] == eps for a in (w, n, y, g)), "wrong endpoint")
    require(n["C"] == y["C"] == cfg.C > 0, "energy cost at the cut")
    require(min(w["E"], w["d"]) >= 0, "energy signs")
    require(w["w"] >= w["ch"]+w["E"]+5*w["d"], "end block")
    for a, end in ((n, 9*n["nu"]), (y, 10*y["nu"]+y["delta"])):
        require(min(a["nu"], a["delta"], a["c"]-end) >= 0, "cost signs")
    return (w["E"], w["d"], w["w"]+934*w["d"], w["w"]+65*w["d"]-13*eps**2,
            n["nu"], n["delta"], n["c"], y["nu"], y["delta"], y["c"])


def check(pool):
    rows = []
    total = 0
    labels = NODES + PRIOR
    for name, (count, data) in zip(labels, pool.map(node, labels), strict=True):
        total += count
        print(f"{name} passed {count} matrix tests at ε = {data['eps']}", flush=True)
        rows.append(data)
    print(f"All {total:,} matrix inequalities passed.", flush=True)
    return compare(rows)


def cover(a, b, cost):
    z = cfg.FRACTION
    require(0 < z <= 1 and cfg.TOP == F(1, 10) + z/1000, "incorrect endpoint")
    twin.band.cover(z*a + (1-z)*b - z*(1-z)*cost, b, z*z*cost)


def compare(rows):
    upper, lower = rows[:4], rows[4:]
    require(profile(*upper, F(101, 1000)) == cfg.ENDPOINTS[0], "upper profile")
    require(profile(*lower, F(1, 10)) == cfg.ENDPOINTS[1], "lower profile")
    a, b = upper[0], lower[0]
    scale = F(801, 800)*F(1, 1000)**2
    need = [v["w"]+934*v["d"] for v in (a, b)]
    z = cfg.FRACTION
    first = max(z*need[0] + (1-z)*need[1] + 1739*scale*z*(1-z), need[1]) + 1739*scale*z*z/4
    cover(first-need[0], first-need[1], 1739*scale)
    twin.band.cover(*(-v["ch"]-1000*v["d"]-F(1, 12000) for v in (a, b)), 1007*scale)
    n, d, c, scale = cfg.GATE
    require(scale == upper[3]["C"] and c >= 71*(n+d), "squared-count scale")
    twin.band.noise(upper[3], lower[3], n, d, c, False)
    print("Endpoint profiles, boundary charges and count estimates passed.", flush=True)
    return dict(upper[3], nu=n, delta=d, c=c), first
