"""Word series for the two multipliers.

Letters 0 and 1 are single bits, 2 is the geometric series on zeros.
For each mode there are two parity components followed by their charges.
"""

from functools import cache
from flint import fmpq as Rat
from itertools import product

unit = ()
zero = (0,)
one = (1,)
loop = (2,)
z1 = (2, 1)


def parity(u):
    return (-1) ** sum(t == 1 or (t >= 4 and t % 4 in (1, 2)) for t in u)


def const(u):
    return int(all(t == 2 or t >= 4 and t % 4 == 0 for t in u))


def add(*pairs):
    ans = {}
    for x, c in pairs:
        for k, v in x.items():
            ans[k] = ans.get(k, 0) + v * c
    return {k: v for k, v in ans.items() if v != 0}


def elem(u):
    return {u: 1}


@cache
def pair(u, v):
    if not u or not v or (u[-1], v[0]) not in ((0, 2), (2, 0)):
        return {u + v: 1}
    if u[-1] == 0:
        return add((pair(u[:-1], v), rho), (pair(u[:-1], v[1:]), -rho))
    return add((pair(u, v[1:]), rho), (pair(u[:-1], v[1:]), -rho))


def times(x, y):
    return add(*[(pair(u, v), a * b) for u, a in x.items() for v, b in y.items()])


def atom(code, i):
    if code < 2:
        return {unit: int(code == i)} if code == i else {}
    if code == 2:
        return {} if i else {loop: 1 / rho}
    a = mode[code // 4 - 1]
    if code % 4 < 2:
        return {(code ^ i,): a[i]}
    # Final-bit sections of a charged product series, on the corresponding end.
    k = code - 2
    s = parity((k,))
    t = 1 - 2 * i
    q = {(code ^ i,): a[i]}
    if isleft:
        u = (k ^ (1 - i),)
        return add(
            (q, 1),
            (elem(u), -s * t * eps * a[1 - i]),
            (masked(u, 1), -2 * s * t * a[1 - i]),
        )
    return add(
        (q, 1),
        (swap((k ^ i,)), 2 * i * s * t * a[i]),
        (elem((k ^ (1 - i),)), s * eps * a[1 - i]),
    )


@cache
def derivative(u, i, front=False):
    if not u:
        return {}
    if front:
        assert not any(t >= 4 and t % 4 >= 2 for t in u)
        return {x[::-1]: v for x, v in derivative(u[::-1], i).items()}
    ans = times(elem(u[:-1]), atom(u[-1], i))
    return add((ans, 1), (derivative(u[:-1], i), 1)) if const(u[-1:]) else ans


def masked(u, i, front=False):
    return (
        times(elem((i,)), derivative(u, i, True))
        if front
        else times(derivative(u, i), elem((i,)))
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
    for c in u:
        f = (c,)
        h = elem(f)
        if c == 2:
            t = {(2, 1, 2): eps / rho}
        elif c >= 4:
            t = {(c + 2,): 1}
        else:
            t = {(1 - c,): eps * (1 if left else parity(f))}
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


# Product weights are the listed binary64 values, interpreted as dyadics.
mode = [
    tuple(Rat(*x.as_integer_ratio()) for x in v)
    for v in [(0.719511, 0.6520313802870226), (0.68145, 0.5646688387896043)]
]
assert all(x * x + y * y < 1 for x, y in mode)


def mult_basis(left):
    k = 2 if left else 3
    words = [t for d in range(int(left), k + 1) for t in product([0, 1], repeat=d)]
    words.extend([(2,), (2, 1), (1, 2), (2, 1, 2), (1, 2, 1), (2, 1, 1), (1, 1, 2)])
    for i in range(len(mode)):
        for s in (0, 1):
            v = (4 * (i + 1) + s,)
            words.extend([v, v + one, loop + v])
            if not left:
                words.append(loop + v + one)
    if left:
        words.append(unit)
    return words


def basis(left):
    cols = mult_basis(left)
    g = [unit, z1, loop] + ([] if left else [one])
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


def configure(r, e, left=True):
    global rho, eps, isleft
    rho = r
    eps = e
    isleft = left
    pair.cache_clear()
    derivative.cache_clear()
