"""Compute the quadratic on one segment and write both integer witnesses to Lean."""
from fractions import Fraction as Q
from math import ceil
from functools import lru_cache
from pathlib import Path

from extensions.trial import data

HERE = Path(__file__).resolve().parent
HEADER = data.HEADER.replace('import TrialSound', 'import CrownTile') + '\nopen Theory.KitaevCut.Trial.Crown\n'
HEIGHT = 10**13
AREA = 10**19


def q(x):
    return f"({x.numerator}/{x.denominator})"


def point(w):
    x = Q(w['b'], 2*w['b']+w['a'])
    return x, x*x*Q(w['z'], 2**107)


@lru_cache(maxsize=1)
def read(group):
    return data.read(HERE / f'group{group}.json.gz')


def pair(label):
    group = sum(int(label) >= edge for edge in (464000, 467000, 470000))
    left, extra = read(group)[str(label)]
    right = {**left, **extra}
    for sector in ('even', 'odd'):
        right[sector] = {**left[sector], 'y': extra[sector]}
    return left, right


def analyze(left, right):
    if any(left[k] != right[k] for k in ('n', 'kg')):
        raise ValueError('incompatible sizes or Gram margins')
    for sector in ('even', 'odd'):
        for k in ('a', 'b'):
            if left[sector][k] != right[sector][k]:
                raise ValueError('transition matrix changed')
    l, f = point(left)
    r, g = point(right)
    if not 0 < l < r < Q(1, 2):
        raise ValueError('invalid segment')
    s = (f-Q(1, 2))/l
    t = (g-Q(1, 2))/r
    b = (t-s)/(r-l)
    a = s-b*l
    if b < 0:
        raise ValueError('nonconvex bound')
    h = Q(ceil(max(f, g)*HEIGHT), HEIGHT)
    mass = (r-l)*((f+g)/2-b*(r-l)**2/6)
    if mass < 0:
        raise ValueError('negative area')
    u = Q(ceil(mass*AREA), AREA)
    return l, r, a, b, h, u


def write(label):
    left, right = pair(label)
    l, r, a, b, h, u = analyze(left, right)
    n, kg = left['n'], left['kg']
    def vectors(side, name, ink):
        if side == 'L':
            x = data.code(ink['a'], 106)
            y = data.code(ink['b'], 106)
        else:
            x = f'L{name}.a'
            y = f'L{name}.b'
        return f"""
def {side}{name} : Ink where
  a := {x}
  b := {y}
  y := {data.code(ink['y'], 112)}
"""

    def gram(p):
        return f"""
theorem gram{p} : E.ok 256 {n} {kg} (E.shifted {n} {kg} L{p}.gram) = true :=
  by decide +kernel
"""

    def residual(w, side, p, other):
        i, j, z, kr = (w[k] for k in ('a', 'b', 'z', 'kr'))
        return f"""
theorem residual{side}{p} : E.ok 800 {n} {kr}
    (E.shifted {n} {kr} ({side}{p}.residual {side}{other} {i} {j} {z})) = true :=
  by decide +kernel

theorem ok{side}{p} : Ink.Checked {side}{p} {side}{other} {n} {i} {j} {z} :=
  Ink.check {side}{p} {side}{other} {n} (kg := {kg}) (kr := {kr}) (by norm_num)
    (by decide +kernel) gram{p} (by decide +kernel) residual{side}{p}
"""

    s = f"\nnamespace CrownAt{label}\n"
    for side, w in zip('LR', (left, right), strict=True):
        for p, sector in zip('PQ', ('even', 'odd'), strict=True):
            s += vectors(side, p, w[sector])
        if side == 'L':
            s += gram('P') + gram('Q')
        s += residual(w, side, 'P', 'Q') + residual(w, side, 'Q', 'P')
    for side, x in zip('LR', (l, r), strict=True):
        s += f"""
theorem at{side} : Support (Ink.even LP LQ {n}) (Ink.odd LP LQ {n})
    {q(a)} {q(b)} {q(x)} :=
  endpoint {side}P {side}Q {n} (by decide) (by norm_num)
    (by norm_num) (by norm_num [cap]) ok{side}P ok{side}Q
"""
    s += f"""
theorem segment : Tile {q(l)} {q(r)} {q(h)} {q(u)} :=
  tile atL atR (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [cap]) (by norm_num [cap]) (by norm_num [primitive])

end CrownAt{label}
"""
    return s
