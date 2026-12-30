"""Rational series in 0, 1 and z = (1 - 0 / radius)^(-1).

A run of zeros of length k has index k. A factor z^k has index -k.
Consecutive indices are separated by a 1. The empty word is (0,).
"""

from functools import cache
from itertools import product

unit = (0,)
zero = (1,)
one = (0, 0)
loop = (-1,)


def bits(s):
    return tuple(len(part) for part in s.split("1"))


def terms(u):
    l = []
    for i, d in enumerate(u):
        if i:
            l.append(one)
        l.extend([zero if d > 0 else loop] * abs(d))
    return l


def parity(u):
    return -1 if len(u) % 2 == 0 else 1


def const(u):
    return int(len(u) == 1 and u[0] <= 0)


def add(*pairs):
    ans = {}
    for x, c in pairs:
        for k, v in x.items():
            ans[k] = ans.get(k, 0) + v * c
    return {k: v for k, v in ans.items() if v != 0}


def elem(u):
    return {u: 1}


def derivative(u, bit, front=False):
    if front:
        return {x[::-1]: v for x, v in derivative(u[::-1], bit).items()}
    d = u[-1]
    if d > 0:
        return {} if bit else {u[:-1] + (d - 1,): 1}
    if bit:
        return {u[:-1]: 1} if len(u) > 1 else {}
    return {u[:-1] + (-k,): 1 / rho for k in range(1, 1 - d)}


@cache
def pair(u, v):
    a, b = u[-1], v[0]
    if a * b >= 0:
        return {u[:-1] + (a + b,) + v[1:]: 1}
    # 0 z = z 0 = rho (z - 1)
    x, y, s = (u, v, 1) if a > 0 else (v[::-1], u[::-1], -1)
    w = x[:-1] + (x[-1] - 1,)
    m = pair(w, y)
    n = pair(w, (y[0] + 1,) + y[1:])
    return {k[::s]: v for k, v in add((m, rho), (n, -rho)).items()}


def times(x, y):
    return add(*[(pair(u, v), a * b) for u, a in x.items() for v, b in y.items()])


def masked(u, i, front=False):
    return (
        times(elem((zero, one)[i]), derivative(u, i, True))
        if front
        else times(derivative(u, i), elem((zero, one)[i]))
    )


def swap(u, front=False):
    if front:
        return {x[::-1]: c for x, c in swap(u[::-1]).items()}
    return add(
        (times(derivative(u, 0), elem(one)), 1),
        (times(derivative(u, 1), elem(zero)), 1),
    )


def charge(u, left):
    x = elem(unit)
    q = {}
    s = 1
    for f in terms(u):
        h = elem(f)
        if f == loop:
            t = {(-1, -1): eps / rho}
        else:
            t = {(one if f == zero else zero): eps * (1 if left else parity(f))}
        if left:
            l = add(*[(masked(w, 1), v) for w, v in x.items()])
            contact = times(l, swap(f, True))
        else:
            l = add(*[(swap(w), v) for w, v in x.items()])
            contact = times(l, masked(f, 1, True))
        q = add((times(q, h), 1), (times(x, t), s), (contact, 2 * s))
        x = times(x, h)
        s *= parity(f)
    return add((q, 1), (swap(u, True), 2)) if left else q


def closure(xs, front=False):
    z = set(xs)
    todo = list(z)
    while todo:
        u = todo.pop()
        for i in (0, 1):
            for v in derivative(u, i, front):
                if v not in z:
                    z.add(v)
                    todo.append(v)
    return sorted(z, key=lambda u: (u != unit, parity(u), len(u), u))


def mult_basis(left, depth=2):
    return (
        [
            bits("".join(s))
            for d in range(int(left), depth + 1)
            for s in product("01", repeat=d)
        ]
        + [loop, (-1, 0), (0, -1), (-1, -1), (0, -1, 0), (-1, 0, 0), (0, 0, -1)]
        + ([unit] if left else [])
    )


def basis(left, depth=2):
    cols = mult_basis(left, depth)
    g = [unit, (-1, 0), loop] + ([] if left else [one])
    p = {unit, zero, one}
    for u in cols:
        p.update(charge(u, left))
        if left:
            p.update(times(masked(u, 0), elem(zero)))
            p.update(times(masked(u, 0), elem(one)))
            p.update(pair(u, zero))
        else:
            p.update(times(swap(u), elem(one)))
        p.update(pair(u, one))
        for v in closure([u], True):
            for j in g:
                p.update(pair(j, v))
    return closure(p | set(cols) | set(g))


def configure(r, e):
    global rho, eps
    rho = r
    eps = e
    pair.cache_clear()
