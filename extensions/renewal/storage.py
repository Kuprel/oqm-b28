"""Storage inequalities and norm estimates at a fixed radius."""

from types import SimpleNamespace

import numpy as np
import scipy.linalg as la
from flint import arb_mat as Ball
from flint import fmpq

from symbols import arr, dot, eye, inv, rational


def bmat(x):
    return Ball(x.tolist())


def kron(a, b):
    return np.kron(a, b)


def positive(x, name="matrix"):
    # Check X>0 via a congruence to a strictly diagonally dominant matrix.
    z = np.asarray(x, dtype=float)
    H = la.inv(la.cholesky((z + z.T) / 2))
    L = Ball(H.tolist())
    G = L.transpose() * bmat(x) * L
    # Positive definiteness of G implies the square congruence is invertible.
    for i, u in enumerate(G.tolist()):
        assert u[i] > sum(abs(t) for j, t in enumerate(u) if i != j), name


def geometry(o, J):
    a = SimpleNamespace()
    a.S = o.S
    a.left = o.left
    assert np.all(J[o.S[:, None] != o.S] == 0)
    a.J = J
    a.F = inv(J)
    a.A = arr([dot(a.F, dot(m, J)) for m in o.A])
    a.b = a.F @ o.b
    a.v = o.v @ J
    a.T = dot(J.T, o.T)
    a.Z = dot(o.Z, J)
    for k in ["q", "y", "ym"]:
        setattr(a, k, dot(J.T, dot(getattr(o, k), J)))
    return a


def checked(o, q, frame, d):
    assert frame.shape == d.shape == (len(o.b), len(o.b))
    J = rational(frame)
    x = geometry(o, J)
    d = rational(d)
    assert np.all(d == d.T)
    x.K = dot(J.T, dot(q, J))
    x.D = d
    g = np.column_stack([x.b, *x.A])
    n = len(x.b)
    Q = dot(g.T, dot(x.K - d, g))
    Q[1 : n + 1, 1 : n + 1] += d
    Q[n + 1 :, n + 1 :] += d
    positive(d)
    positive(Q)
    return x


def tiny(o):
    m = o.multiplier
    i = [o.h.index(x) for x in m]
    E = eye(len(o.b))[i]
    # Each final-bit section of the multiplier series lies in their span.
    other = np.ones(len(o.b), dtype=bool)
    other[i] = False
    assert np.all(o.A[:, i][:, :, other] == 0)
    assert np.all(o.y[other] == 0) and np.all(o.y[:, other] == 0)
    U = arr([a[i][:, i] for a in o.A])
    return SimpleNamespace(A=U, b=o.b[i], y=o.y[i][:, i], v=o.v[i], E=E)


def gram(s):
    # Coordinate Gram matrix for the boundary series.
    x = eye(len(s.b) ** 2) - sum(kron(d, d) for d in s.A)
    return (inv(x) @ np.kron(s.b, s.b)).reshape(len(s.b), -1)


def overlap(l, r, z):
    a, b = tiny(l), tiny(r)
    m, n = len(a.b), len(b.b)
    V = gram(a)
    W = gram(b)
    I, J = eye(m), eye(n)
    R = eye(m * n)
    P = inv(R - sum(kron(p, q.T) for p, q in zip(a.A, b.A))) - R
    H = dot(kron(I, W), dot(P, kron(V, J)))
    G = kron(V, W) + H + H.T + R * fmpq(1, 10**6)
    X = dot(kron(a.y, J), dot(P, kron(I, b.y)))
    Y = dot(X, G)
    positive(G, "cross gram")
    positive(G * (z * z) - dot(Y.T, dot(G, Y)), "overlap norm")


def checks(os, data, prefix):
    l, r = os
    beta, gamma, delta = fmpq(73, 200), fmpq(19, 125), fmpq(3, 250)
    left = np.outer(l.v, l.v)
    right = np.outer(r.v, r.v)

    def q(o, y, i):
        name = prefix + "_" + str(i)
        return checked(o, y, data[name + "J"], data[name + "D"])

    a = q(l, l.q + beta * l.y - gamma * left, 0)
    b = q(r, r.y + r.q * (1 / beta) - delta * right, 1)
    q(l, l.q - left * fmpq(2, 5), 2)
    q(r, r.y - right * fmpq(71, 100), 3)
    q(l, l.y + left * fmpq(81, 10), 4)
    q(r, right * fmpq(144, 100) - r.y, 5)
    overlap(l, r, fmpq(57, 100))
    return a, b
