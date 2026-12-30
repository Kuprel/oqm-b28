"""Ball arithmetic for weighted rational series on a binary alphabet."""

import numpy as np
import scipy.linalg as la
from flint import arb, ctx
from flint import arb_mat as Ball
from scipy.sparse.linalg import LinearOperator, gmres

ctx.prec = 192


def mid(B):
    return np.array(B.tolist(), dtype=float)


def point(t):
    return Ball(np.asarray(t, dtype=float).tolist())


def row(v):
    return point(np.array(v, ndmin=2))


def eye(d):
    return point(np.eye(d))


def transpose(X):
    return X.transpose()


def number(t):
    return float(t.abs_upper())


def checksmall(B, t):
    # Binary64 approximation proposes a component bound, which arb verifies.
    w = arb(0, t)
    if not all(w.contains(x) for x in B.entries()):
        raise ValueError(("residual too large", max(map(number, B.entries())), t))
    return w.rad().upper()


def stable(A, s):
    # Confirm stability through a strict Lyapunov inequality.
    d = A[0].nrows()
    P, Q = [mid(a * s) for a in A]
    H = solve(P, Q, P, Q, np.eye(d))
    L = point(la.cholesky((H + H.T) * 0.5, lower=True))
    R = L * L.transpose()
    J = R - eye(d)
    for a in A:
        J -= (a * R * a.transpose()) * (s * s)
    bound = checksmall(J, 1.0e-7)
    assert bound * d < arb(".5")
    return 2 * R.trace()


def solve(P, Q, U, V, D):
    m, n = D.shape
    if not D.any():
        return D

    def f(v):
        x = v.reshape(m, n)
        return (x - P @ x @ U.T - Q @ x @ V.T).ravel()

    F = LinearOperator((m * n, m * n), dtype="float64", matvec=f)
    x, stat = gmres(F, D.ravel(), rtol=2.0e-13, atol=0.0, restart=56, maxiter=6)
    if stat:
        print("GMRES code", stat, flush=True)
    return x.reshape(m, n)


def stein(a, b, D, tol=1.0e-29, symmetric=False):
    if a is None or b is None:
        return D.mid(), checksmall(D - D.mid(), tol)
    P, Q, U, V = map(mid, [*a, *b])
    X = Ball(D.nrows(), D.ncols())
    E = D
    for j in range(5):
        X += point(solve(P, Q, U, V, mid(E)))
        if symmetric:
            X = (X + X.transpose()) * arb(0.5)
        X = X.mid()
        E = D - X + a[0] * X * b[0].transpose() + a[1] * X * b[1].transpose()
        if j >= 1:
            try:
                return X, checksmall(E, tol)
            except ValueError:
                pass
    raise ValueError(("accuracy", np.max(abs(mid(E))), max(map(number, E.entries()))))


def hcat(*v):
    return Ball([[x for u in v for x in u.entries()]])


def data(z, e, small=False):
    a, A, b, s = [
        z[k] for k in (("a0", "T0", "b0", "s0") if small else ("a", "A", "b", "s"))
    ]
    assert s.ndim == 1 and np.all((s == 1) | (s == -1))
    d = len(s)
    assert A.shape == (2, d, d) and a.shape == b.shape == (d,)
    assert not a[s == -1].any() and not b[s == -1].any()
    assert not A[(s[:, None] * s)[None] != np.array([1, -1])[:, None, None]].any()
    a = row(a)
    b = row(b).transpose()
    if not small:
        assert (a * b)[0, 0] > 0
        a = a * (e / (2 * (a * b)[0, 0]))
    return a, tuple(map(point, A)), b


def residual(W, r, e, reg="1e-24", tol=2.0e-29):
    # Blocks in the order (charge prefix, one-bit delay, W, terminal pair, W).
    a, A, b = W
    d = b.nrows()
    lengths = [d, d, d, 2, d]
    ba = a * (eye(d) - A[0]).inv()
    bc = (eye(d) - A[0]).inv() * b
    heads = [a, a * (e + 2), a, hcat(a * b, row([0])), (-e) * ba * A[1]]
    end = [Ball(d, 1), Ball(d, 1), A[1] * (2 * b + bc * e), row([0, -2]).transpose(), b]
    edges = []
    for j in [0, 1]:
        k = 1 - 2 * j
        z = A[j] * (k * r)
        m = [
            {0: z, 1: z * (e + 2 * j)},
            {4: A[1 - j] * r},
            {2: A[j] * r},
            {},
            {4: A[j] * r},
        ]
        if j:
            m[2][3] = Ball([(A[1] * b).entries(), b.entries()]).transpose() * r
            m[2][4] = (b * ba - bc * a) * (e * r)
            m[3][4] = Ball([a.entries(), Ball(1, d).entries()]) * (-2 * r)
        else:
            m[3][4] = Ball([Ball(1, d).entries(), a.entries()]) * (-2 * r)
        edges.append(m)
    diag = [tuple(u[i][i] for u in edges) if i in (0, 2, 4) else None for i in range(5)]
    X = {}
    out = arb(0)
    sigma = arb(reg)
    err = arb(0)
    for i in reversed(range(5)):
        for j in reversed(range(i, 5)):
            D = end[i] * end[j].transpose()
            if i == j:
                D += eye(lengths[i]) * sigma
            for m in edges:
                for k, p in m[i].items():
                    for l, q in m[j].items():
                        if k != i or l != j:
                            D += p * X[k, l] * q.transpose()
            Z, v = stein(diag[i], diag[j], D, tol=tol, symmetric=(i == j))
            err += v * (lengths[i] + lengths[j])
            X[i, j] = Z
            X[j, i] = Z.transpose()
            out += (heads[i] * Z * heads[j].transpose())[0, 0] * (1 if i == j else 2)
    assert err < sigma, (err, sigma)
    assert out >= 0
    return out.sqrt()


def join(D, S):
    a, A, b = D
    x, Y, z = S
    m, n = a.ncols(), x.ncols()

    def cat(h, k):
        return Ball(
            [u + [0] * n for u in h.tolist()] + [[0] * m + v for v in k.tolist()]
        )

    return (
        hcat(a, -x),
        [cat(*g) for g in zip(A, Y)],
        hcat(b.transpose(), z.transpose()).transpose(),
    )


def gram(A, b, s, height):
    V = tuple(a * s for a in A)
    d = b.nrows()
    X, t = stein(V, V, b * b.transpose(), tol=1.0e-33, symmetric=True)
    return X + Ball(d, d, [arb(0, height * t * d)] * (d * d))


def hardy(W, t, rs, epsilon=".112"):
    a, A, b = W
    Y = [x.transpose() for x in A]
    n = b.nrows()
    tb = stable(A, t)
    ta = stable(Y, t)
    R = gram(A, b, t, tb)
    L = gram(Y, a.transpose(), t, ta)
    f = (a * R * a.transpose())[0, 0].sqrt()
    d = a * (eye(n) - A[0]).inv()
    h = (d * R * d.transpose())[0, 0].sqrt()
    u = (eye(n) - A[0]).inv() * b
    j = (u.transpose() * L * u)[0, 0].sqrt()
    ret = []
    for s in rs:
        l = gram(Y, a.transpose(), s, ta)
        q = gram(A, b, s, tb)
        cap = (a * q * a.transpose())[0, 0]
        g = l * b
        k = q * a.transpose()
        cs = (t * t / (t * t - s * s)).sqrt()

        def op(v, H, cap=cap, cs=cs):
            z = (v.transpose() * H * v)[0, 0] - cap**2
            return (cap + 2 * (cs**2 - 1).sqrt() * z.sqrt()).sqrt()

        x = op(g, R)
        y = op(k, L)
        e = arb(epsilon)
        bound = (
            (x + y) * (e * s * s / (s - 1) + 2 * s * s)
            + y * 2 * s
            + cs * s * (2 * f + e * (h + j))
        )
        ret.append(bound)
    return ret
