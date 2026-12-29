#!/usr/bin/env python3
"""Check all matrices, interpolations, cut weights and local decision bounds in exact arithmetic."""
import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.field import verify as field  # noqa: E402
from extensions.localized import settings  # noqa: E402

require = field.require
scales = field.depth.scales
SIZE, ENTRY, ZERO = scales.CELLS, scales.ENTRY, scales.HALF
UNIT = 1 << 32
TURN = F(6226, 10000)


def node(label):
    folder = HERE if label.endswith("094") else field.HERE
    if label.startswith("B"):
        return field.operators.noise(label, folder=folder)
    with patch.object(field.peak, "HERE", folder):
        return field.peak.node(label)


def sine(w, z):
    """Squared sine, before rounding. The ratio is constant outside [-w, w]."""
    if z <= -w:
        return 0, 1
    if z >= w:
        return 1, 1
    a, b = 186*w*w - 10*(z+w)**2, 73*w*(z+w)
    return (2*a*b)**2, (a*a + b*b)**2


def check_step(left, old, middle, new, setting, scale):
    """Use the actual angle at the corners and the actual energy multiplier."""
    tl, sl, wl, tr, sr, wr, shift, width = setting[:8]
    require(all(type(k) is int and k >= 0 for k in setting[:8]), "invalid decision")
    require(min(wl, wr, width) > 0 and 13*800 <= 2*shift*scale.n, "invalid width or shift")
    gamma = scale.gamma
    loss = gamma*F(800**2, 4*width**2)
    rate = gamma*(F(5, 2)+2*loss)
    ql, qr = (TURN*F(800, w)**2 for w in (wl, wr))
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


def check_tables(pool, data, numbers, between, first, closed):
    """Verify the geometric estimates without using any of the stored costs."""
    # For r = (1+u)^2, bound 146(186+10r) / ((186-10r)^2+73^2 r)
    # by 0.789 using the discriminant of the difference polynomial.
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
    tasks = [("first table", pool.submit(field.peak.first_table, tables[0], numbers, first))]
    for j, setting in enumerate(data["levels"]):
        scale = field.depth.InnerScale(numbers, between, j)
        for left in (False, True):
            task = pool.submit(check_step, left, tables[j], middle[j], tables[j+1], setting, scale)
            tasks.append((f"level {j}", task))
    for label, task in tasks:
        problem = task.result()
        require(problem is None, f"{label}, {problem}")
    print(f"The first table and {levels} doublings are correct for all cells.", flush=True)
    return scales.check_closed(tables[-1], numbers, between, closed, F(data["closed"], ENTRY), levels)


if __name__ == "__main__":
    require(settings.TOP == F(47, 500), "wrong upper endpoint")
    with patch.object(scales, "check_tables", check_tables):
        field.verify(("W094", "N094", "B094", "G094", "W092", "N092", "B092", "G092"),
                     node, settings, HERE, F(23, 250))
