"""Ball arithmetic certificates for the change of the two derivative terms."""

from residual import Ball, mid, point, row, eye, checksmall
import numpy as np
import scipy.linalg as la


def stack(*m):
    return Ball([v for x in m for v in x.tolist()])


def dynamics(w, r, e, left):
    a, A, b = w
    d = a.ncols()
    if not left:
        a, A, b = b.transpose(), tuple(T.transpose() for T in A), a.transpose()
    j = d + 1 + int(left)
    basis = np.eye(j + 3)
    X = point(basis[:d])
    s, t, z = [row(v) for v in basis[-3:]]
    u = s - t / r
    T0, T1 = [c * r for c in A]
    q = (eye(d) - A[0]).solve(b)
    t1 = row(basis[d])
    out = a * X
    if left:
        j1 = row(basis[d + 1])
        out -= t1 * (2 * r * (a * b)[0, 0])
        f0 = stack(T0 * X, u * 0, u, t)
        f1 = stack(
            T1 * X
            + (b * s - q * u) * (e * r)
            - (T1 * b) * t1 * (2 * r)
            - (b * j1) * (2 * r * r),
            u,
            u * 0,
            z,
        )
        return u, out, f0, [f1]
    f0 = stack(T0 * X - (b * t1) * (2 * r * r), u * 0, t)

    def f1(h):
        return stack(T1 * X + (q * u - b * s) * (e * r) - (b * u) * (2 * h * r), u, z)

    return u, out, f0, [f1(0), f1(1)]


def pos(A):
    # Positivity of a square congruence suffices.
    M = mid(A)
    L = la.cholesky((M + M.T) * 0.5, lower=True)
    B = point(la.solve_triangular(L, np.eye(len(L)), lower=True))
    d = len(M)
    checksmall(B * A * B.transpose() - eye(d), 0.25 / d)


def certify(model, h, choices):
    u, out, X, Y = model
    n = X.nrows()
    assert len(choices) == len(Y)
    S = []
    for z in choices:
        assert z.shape == (n, n) and np.isfinite(z).all()
        a = point(z)
        S.append((a + a.transpose()) / 2)
    assert S[0][n - 1, n - 1] < 0
    C = (u.transpose() * u) * (h * h) - out.transpose() * out - X.transpose() * S[0] * X
    R = point(np.eye(n, n + 2))
    for T, A in zip(S, Y):
        pos(C + R.transpose() * T * R - A.transpose() * S[-1] * A)
