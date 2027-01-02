"""Verify the trial inequalities independently, by direct integer products."""
import sys
from fractions import Fraction as Q
from pathlib import Path
from math import ceil
from contextlib import redirect_stdout
from io import StringIO

sys.path.insert(0, str(Path.cwd()))
from extensions.trial import verify as single  # noqa: E402
from parts import grid  # noqa: E402
from span import pair, analyze, AREA  # noqa: E402

FLOOR = Q(460135, 10**6)
START = Q(46088063, 10**8)


def inspect(group, exact=True):
    h, u, entries = 0, 0, 0
    ix = grid(group)
    for i, j in zip(ix, ix[1:]):
        left, right = pair(i)
        l, r, a, b, g, v = analyze(left, right)
        if l != (START if i == 460880 else Q(i, 10**6)) or r != Q(j, 10**6):
            raise ValueError(f'unexpected segment {i}')
        if exact:
            for w, x in ((left, l), (right, r)):
                with redirect_stdout(StringIO()):
                    y, d = single.verify(w)
                if y != x or x*x*d/2 != Q(1, 2)+a*x+b*x*x:
                    raise ValueError(f'bad quadratic on {i}')
                entries += 4*w['n']**2
            print(f'{i}, {j} passed in both sectors at both endpoints, dimension {2*w["n"]}', flush=True)
        if b < 0 or g < max(Q(1, 2)+a*t+b*t*t for t in (l, r)):
            raise ValueError('invalid height bound')
        if (r-l)/2+a*(r*r-l*l)/2+b*(r**3-l**3)/3 > v:
            raise ValueError('invalid area bound')
        h = max(h, g)
        u += v
    print(f'Group {group} includes {len(ix)-1} intervals, height ≤ {h}, area ≤ {u}.', flush=True)
    return h, u, entries


def main(exact=True):
    values = [inspect(i, exact) for i in range(4)]
    height = max(max(z[0] for z in values), (START-FLOOR)**2/(2*FLOOR**2))
    left = Q(ceil((START-FLOOR)**3/(6*FLOOR**2)*AREA), AREA)
    area = sum(z[1] for z in values) + left
    print(f'Left area ≤ {left}. Total height ≤ {height}, area ≤ {area}.')
    if exact:
        print(f'Passed {sum(z[2] for z in values):,} integer entry tests.')
    return height, area


if __name__ == '__main__':
    main()
