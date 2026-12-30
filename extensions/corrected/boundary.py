"""Two-ended multiplier and the finite-rank modification on opposite parities."""

from types import SimpleNamespace
import numpy as np
from flint import fmpq
from modes import configure, loop, z1, one, pair, parity, unit, zero
from symbols import arr, dot, eye, inv, zeros
from storage import gram, kron, positive, tiny
from matrix import Form

TEST_WORDS = ((0,), (0, 0), (1, 1), (0, 1, 1), (1, 0, 1))


def indices(l, h, s):
    return np.where(
        np.outer([parity(u) for u in l.multiplier], [parity(u) for u in h.multiplier])
        == s
    )


def overlap(l, h, D, d):
    # D acts on the even columns of the unscaled multiplier split map.
    a, b = tiny(l), tiny(h)
    m, n = len(a.b), len(b.b)
    V = gram(a)
    W = gram(b)
    I, J = eye(m), eye(n)
    R = eye(m * n)
    P = inv(R - sum(kron(p, q.T) for p, q in zip(a.A, b.A))) - R
    H = dot(kron(I, W), dot(P, kron(V, J)))
    G = kron(V, W) + H + H.T + R * fmpq(1, 10**6)
    O = dot(kron(a.y, J), dot(P, kron(I, b.y)))

    def flat(s):
        x, y = indices(l, h, s)
        return x * n + y

    x, y = flat(1), flat(-1)
    assert D.shape == (len(y), len(x))
    E = G[np.ix_(x, x)]
    F = G[np.ix_(y, y)]
    Z = dot(D - O.T[np.ix_(y, x)], E)
    positive(G, "split Gram matrix")
    positive(E * (d * d) - dot(Z.T, dot(F, Z)), "overlap norm")


def vacancy(l, h, a, b, r, e):
    def indicator(o, u):
        return eye(len(o.b))[o.h.index(u)]

    y = np.outer(a.y @ a.b, b.y @ b.b)
    z = -(e / r) * (np.outer(indicator(l, z1), h.v) + np.outer(l.v, indicator(h, z1)))
    z -= (2 / r) * np.outer(l.v, indicator(h, one))
    z -= l.eta * np.outer(l.y @ l.b, h.v)
    return y, dot(a.J.T, dot(z, b.J))


def extras(l, h, a, b):
    # Evaluate the unmodified multiplier on each of the five words.
    def response(o, word, i=None):
        v = o.b
        for d in word:
            v = o.A[d] @ v
        z = o.y @ v
        if i is None:
            return z
        x = zeros(len(z))
        for w in o.multiplier:
            for u, c in pair(w, (zero, one)[i]).items():
                x[o.h.index(u)] += c * z[o.h.index(w)]
        return x

    for w in TEST_WORDS:
        U = zeros(3, len(a.b), len(b.b))
        for i in range(len(w) + 1):
            for j in range(i, len(w) + 1):
                mid = w[i:j]
                p = mid[0] if len(mid) > 1 else None
                q = mid[-1] if len(mid) > 2 else None
                f = response(l, w[:i], p)
                g = response(h, w[j:][::-1], q)
                if p is not None:
                    mid = mid[1:]
                if q is not None:
                    mid = mid[:-1]
                U[1 + mid[0] if mid else 0] += np.outer(f, g)
        yield [dot(a.J.T, dot(X, b.J)) for X in U]


def end(o, k, a, b):
    # Both the contact term of the original multiplier and the crossing
    # term of the finite-rank modification use the same geometric sum.
    i, j = tiny(o), tiny(k)
    n, m = len(j.b), o.M.shape[1]
    src = [o.h.index(u) for u in (o.multiplier if o.left else [unit, z1, loop, one])]
    R = eye(n * m)
    G = R - sum(kron(v, u.T) for v, u in zip(o.M, j.A))
    W = dot(kron(o.T[src], eye(n)), inv(G) - R)
    U = dot(j.E, b.J)
    V = dot(j.y, U)
    rows = []
    for p, q in enumerate(src):
        for v in range(n):
            H = W[n * p + v].reshape(m, n)
            rows.append((np.outer(a.J[q], U[v]), dot(a.Z.T, dot(H, V))))
    S, C, H = o.short, o.cont, o.inj
    if o.left:
        t = arr([fmpq(1, 6) ** u.count(2) for u in o.multiplier])
        S = np.hstack([S, np.diag(-o.eta / t)])
        C = np.hstack([C, zeros(len(t), len(t))])
        H = np.hstack([H, gram(i) * t])
    # W_{p v,c j}. Contract c with the injection on the current end and
    # v with the unmodified opposite list. Leave j as the output coordinate.
    A = W.reshape(len(src), n, m, n).transpose(2, 0, 3, 1).reshape(m, -1)
    L = dot(H, A).reshape(len(i.b), len(src), n, n).transpose(0, 2, 1, 3)
    cross = dot(L.reshape(-1, n), U).reshape(len(i.b), n, len(src), -1)
    return SimpleNamespace(
        E=dot(i.E, a.J),
        S=dot(S, a.J),
        C=dot(C, a.J),
        src=a.J[src].T,
        cross=cross,
        rows=rows,
        small=i,
    )


def correction(l, h, L, R, D, s, z):
    # Linear functionals of the parity-s X, indexed by parity -s.
    p = indices(l, h, s)
    x, y = indices(l, h, -s)
    if s == -1:
        D = D.T
    assert D.shape == (len(x), len(p[0]))
    for row, i, j in zip(D, x, y):
        A = zeros(len(L.E), len(R.E))
        A[p] = row
        X = dot(L.E.T, dot(A, R.E))
        Z = (
            np.outer(L.S[i], R.E[j])
            + s * np.outer(L.E[i], R.S[j])
            - 2 * s * np.outer(L.C[i], R.C[j])
        )
        Z += dot(L.src, L.cross[i, j]) + s * dot(R.src, R.cross[j, i]).T
        if s == -1:
            Z -= z * (L.small.b[i] * R.small.b[j])
        yield X, Z


def split(o, w):
    x = o.b
    for i in w:
        x = o.A[i] @ x
    return x


def additional(l, h, L, R, D, w):
    # Project the extra multiplier evaluated at w back to the X coordinates.
    A = sum(
        np.outer(split(L.small, w[:k]), split(R.small, w[k:][::-1]))
        for k in range(len(w) + 1)
    )
    B = zeros(len(L.E), len(R.E))
    B[indices(l, h, -1)] = D @ A[indices(l, h, 1)]
    return dot(L.E.T, dot(B, R.E))


def assemble(os, a, b, r, e, ends, D, s, tau, shift):
    l, h = os
    L, R = ends
    configure(r, e)
    m, n = len(a.v), len(b.v)
    signs = a.S[:, None] * b.S
    x, y = np.where(signs == s), np.where(signs == -s)
    ix = [x, x, y]
    F = Form(ix, shift)

    def tensor(A, B):
        F.tensor(0, 0, A, B)

    def sym(V, W):
        F.rank(V[x] * fmpq(1, 2), W[x])
        F.rank(W[x] * fmpq(1, 2), V[x])

    flip = (b.S[:, None] * b.S).astype(int) if s < 0 else 1
    Db = b.D * flip
    Kb = b.K * flip
    tensor(a.K, Db)
    tensor(a.D, Kb - Db)
    tensor(-4 * np.outer(a.v, a.v), b.y)
    for j in [1, 2]:
        F.tensor(j, j, a.D, Db)
    tensor(-s * a.ym, b.ym)
    tensor(-s * a.ym.T, b.ym.T)
    for v, w in L.rows:
        sym(v, w)
    for v, w in R.rows:
        sym(v.T, w.T * s)
    u, z = vacancy(l, h, a, b, r, e)
    if s < 0:
        sym(-u, z)
        for w, Z in zip(TEST_WORDS, extras(l, h, a, b)):
            Z[0] += additional(l, h, L, R, D, w)
            t = np.concatenate([v[i] for v, i in zip(Z, ix)])
            F.rank(t, t, True)
    for X, Z in correction(l, h, L, R, D, s, z):
        sym(X, Z)
    # Vanishing constraints for nonempty words, as in the companion proof.
    A = [eye(m) - np.outer(a.b, a.v), -a.A[0], -a.A[1]]
    B = [eye(n) - np.outer(b.b, b.v), -b.A[0], -b.A[1]]
    z = np.outer(a.v, b.v)[x]
    F.rank(tau * z, z)
    for i in range(3):
        for j in range(i + 1):
            F.tensor(i, j, dot(A[i].T, A[j]) * tau, eye(n))
            F.tensor(i, j, eye(m), dot(B[i].T, B[j]) * tau)
    return F
