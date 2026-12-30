"""The two endpoint symbols for the renewal equation."""

from types import SimpleNamespace

import numpy as np
from flint import arb, arb_mat, fmpq

from series import (
    add,
    basis,
    cache,
    charge,
    configure,
    const,
    derivative,
    elem,
    loop,
    masked,
    mult_basis,
    one,
    pair,
    parity,
    swap,
    times,
    unit,
    zero,
)


def arr(x):
    return np.array(x, dtype=object)


def eye(n):
    return arr(np.eye(n, dtype=int).tolist())


def zeros(*shape):
    return np.zeros(shape, dtype=object)


def inv(x):
    return arr(arb_mat(x.tolist()).inv().tolist())


def dot(a, b):
    if a.ndim == 1 or b.ndim == 1:
        return a @ b
    return arr((arb_mat(a.tolist()) * arb_mat(b.tolist())).tolist())


def rational(x):
    return np.array([arb(float(t)) for t in x.flat], dtype=object).reshape(x.shape)


def joint(W, r, e, left):
    a, A, b, pi = W
    if not left:
        a, A, b = b, A.transpose(0, 2, 1), a
    d = len(b)
    p = np.r_[a, 0, a @ b if left else 1, 0, 0, 1]
    M = zeros(2, d + 5, d + 5)
    M[:, :d, :d] = A
    M[1, :d, d] = b
    M[1, :d, d + 2] = inv(eye(d) - A[0]) @ b * e
    if left:
        M[1, :d, d + 1] = A[1] @ b
        M[1, d + 1, d + 2] = M[0, d, d + 2] = 2
    else:
        M[0, :d, d + 1] = b
        M[1, d + 1, d + 2] = -2
    M *= r
    if not left:
        M[1, d, d + 3] = 1
    z, _, t, u, v = eye(d + 5)[d:]
    parts = (
        [(unit, -t), ((-1, 0), -v * (e / r)), (loop, z * e)]
        if left
        else [
            (unit, t),
            ((-1, 0), v * (e / r)),
            (loop, -z * e),
            (one, v * (2 / r) - 2 * u),
        ]
    )
    return p, M, parts, np.r_[pi, -1, 1, -1, 1, 1]


def make(W, r, e, left, coeff, depth=2):
    configure(r, e)
    vs = mult_basis(left, depth)
    h = basis(left, depth)
    n = len(h)
    assert coeff.shape == (len(vs), len(vs))
    assert np.all(coeff == coeff.T)
    for i, u in enumerate(vs):
        for j, v0 in enumerate(vs):
            if (parity(u) != parity(v0)) != left:
                assert coeff[i, j] == 0
    p, M, parts, sign = joint(W, r, e, left)
    d = len(p)
    J = inv(eye(d) - M[0] * (1 / r))

    @cache
    def cuts(u):
        # Sum T_w times the initial section of u obtained by stripping w.
        # Only a leading geometric series can produce a self term.
        ans = {u: eye(d)}
        for i in range(2):
            for v, w in derivative(u, i, True).items():
                if v != u:
                    for k, a in cuts(v).items():
                        ans[k] = ans.get(k, 0) + dot(M[i], a) * w
        if u[0] < 0:
            ans = {k: dot(J, a) for k, a in ans.items()}
        return ans

    def col(poly):
        a = zeros(n + d)
        for u, c in poly.items():
            a[h.index(u)] += c
        return a

    def v(u):
        return col(elem(u))

    B = arr([const(u) for u in h])
    A = arr([[col(derivative(u, i))[:n] for u in h] for i in [0, 1]])
    G = zeros(n + d, n + d)
    if left:
        for u, k in zip([unit, zero, one], [4, -4, -4]):
            G += k * np.outer(v(u), v(u))
    Y = zeros(n + d, n + d)
    S = zeros(d, n)
    T = zeros(n + d, d)
    Ym = zeros(n + d, n + d)
    for u, a in parts:
        T += np.outer(v(u), a)
    G[:, n:] += T
    H = arr([v(u) for u in vs])
    D = coeff @ H
    for i, u in enumerate(vs):
        y = D[i]
        Y += np.outer(v(u), y)
        s = parity(u)
        z = col(charge(u, left))
        G += np.outer(z, y) * (1 if left else -1)
        for j in [0, 1] if left else [1]:
            w = masked(u, 0) if left else swap(u)
            x = col(times(w, elem((zero, one)[j])))
            yp = coeff[i] @ arr(
                [col(pair(m, (one, zero)[j] if left else one)) for m in vs]
            )
            G -= 2 * s * np.outer(x, yp)
        m = (
            add((elem(u), 1), (masked(u, 0), -1))
            if left
            else {k: c * s for k, c in swap(u).items()}
        )
        Ym += np.outer(col(m), y)
        fr = {k: p @ a for k, a in cuts(u).items()}
        t = sum((a for k, a in fr.items() if const(k)), zeros(d))
        S += np.outer(t, y[:n])
        for g, a in parts:
            f = {k: z @ a for k, z in fr.items()}
            G += np.outer(col(times(elem(g), f)) - v(g) * (t @ a), y)
    AA = zeros(2, n + d, n + d)
    AA[:, :n, :n] = A
    AA[:, n:, n:] = M.transpose(0, 2, 1)
    for i in [0, 1]:
        AA[i, n:, :n] = dot(S, A[i])
    Z = eye(n + d)[n:]
    b = np.r_[B, S @ B]
    unit_col = v(unit)
    sd = [parity(u) for u in h]
    sig = np.r_[sd, sign * (-1 if left else 1)]
    return SimpleNamespace(
        A=AA,
        b=b,
        q=(G + G.T) * fmpq(1, 2),
        y=Y,
        M=M.transpose(0, 2, 1),
        T=T,
        Z=Z,
        ym=Ym,
        v=unit_col,
        S=sig,
        left=left,
        h=h,
        multiplier=vs,
        eta=0,
    )
