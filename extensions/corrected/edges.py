"""The two endpoint symbols for the renewal equation."""

import numpy as np
from flint import fmpq
from types import SimpleNamespace
from symbols import arr, eye, zeros, inv, dot
from modes import (
    cache,
    unit,
    one,
    zero,
    z1,
    loop,
    configure,
    mult_basis,
    basis,
    mode,
    derivative,
    const,
    elem,
    add,
    times,
    charge,
    parity,
    masked,
    pair,
    swap,
)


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
        [(unit, -t), (z1, -v * (e / r)), (loop, z * e)]
        if left
        else [(unit, t), (z1, v * (e / r)), (loop, -z * e), (one, v * (2 / r) - 2 * u)]
    )
    return p, M, parts, np.r_[pi, -1, 1, -1, 1, 1]


def make(W, r, e, left, coeff):
    configure(r, e, left)
    vs = mult_basis(left)
    h = basis(left)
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
    def product_inverse(k):
        x, y = mode[k // 4 - 1]
        L = eye(d) - x * M[0]
        H = y * M[1]
        return inv(np.block([[L, -H], [-H, L]]))

    @cache
    def cuts_product(k, t):
        # Solve the two simultaneous initial-bit section recursions.
        # The remaining sections come from the trailing factor t.
        z = zeros(2 * d, d)
        ans = {
            (k,) + t: np.vstack([eye(d), zeros(d, d)]),
            (k + 1,) + t: np.vstack([zeros(d, d), eye(d)]),
        }
        for i in [0, 1]:
            for v, w in derivative(t, i, True).items():
                for j, a in cuts(v).items():
                    if j not in ans:
                        ans[j] = z.copy()
                    ans[j][:d] += dot(M[i], a) * w
        return {u: dot(product_inverse(k), b) for u, b in ans.items()}

    @cache
    def cuts(u):
        if u and u[0] >= 4:
            a = u[0] % 2
            return {
                j: b[a * d : (a + 1) * d]
                for j, b in cuts_product(u[0] - a, u[1:]).items()
            }
        ans = {u: eye(d)}
        for i in range(2):
            for v, w in derivative(u, i, True).items():
                if v != u:
                    for k, a in cuts(v).items():
                        ans[k] = ans.get(k, 0) + dot(M[i], a) * w
        if u and u[0] == 2:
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
    short = []
    cont = []
    inj = []
    for i, u in enumerate(vs):
        y = D[i]
        Y += np.outer(v(u), y)
        s = parity(u)
        z = col(charge(u, left))
        short.append(z * (1 if left else -1))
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
        cont.append(col(m))
        fr = {k: p @ a for k, a in cuts(u).items()}
        t = sum((a for k, a in fr.items() if const(k)), zeros(d))
        S += np.outer(t, y[:n])
        inj.append(t)
        for g, a in parts:
            f = {k: z @ a for k, z in fr.items()}
            short[-1] += col(times(elem(g), f))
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
        multiplier=vs,
        eta=0,
        short=arr(short),
        cont=arr(cont),
        inj=arr(inj),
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
    )


from copy import copy
from storage import tiny, gram


def shift(o, eta):
    # The extra states sum the prefix correlations in the square of Y_l.
    assert o.left and eta > 0
    y = copy(o)
    y.eta = eta
    f = tiny(o)
    n, k, m = len(o.b), len(f.b), len(o.M[0])
    H = gram(f)
    # Scale the coordinates with a factor 1/6 per geometric series.
    t = arr([fmpq(1, 6) ** u.count(2) for u in o.multiplier])
    W = dot(dot(H, f.y), f.E) * t[:, None]
    G = -eta * dot(f.E.T, f.y) * (1 / t)
    y.A = zeros(2, n + k, n + k)
    y.A[:, :n, :n] = o.A
    y.A[:, n:, n:] = f.A * t[:, None] * (1 / t)
    for i in (0, 1):
        y.A[i, n:, :n] = dot(W, o.A[i])
    y.b = np.r_[o.b, W @ o.b]
    y.v = np.r_[o.v, zeros(k)]
    y.S = np.r_[o.S, [-parity(u) for u in o.multiplier]]
    for name in ["ym", "q", "y"]:
        z = zeros(n + k, n + k)
        z[:n, :n] = getattr(o, name)
        setattr(y, name, z)
    y.q[:n, :n] -= dot(G, W)
    y.q[:n, n:] = G
    y.q[n:, :n] = G.T
    y.M = zeros(2, m + k, m + k)
    y.M[:, :m, :m] = o.M
    y.M[:, m:, m:] = y.A[:, n:, n:]
    y.T = zeros(n + k, m + k)
    y.T[:n, :m] = o.T
    y.T[:n, m:] = G
    y.Z = zeros(m + k, n + k)
    y.Z[:m, :n] = o.Z
    y.Z[m:, n:] = eye(k)
    return y


def restrict(o):
    # For the two bounds on U alone, use only its section-closed list.
    h = copy(o)
    s = tiny(o)
    h.A, h.b, h.v, h.y = s.A, s.b, s.v, s.y
    h.h = o.multiplier
    h.S = np.array([parity(t) for t in h.h])
    h.q = h.ym = zeros(len(h.h), len(h.h))
    h.Z = zeros(1, len(h.h))
    h.T = h.Z.T
    return h
