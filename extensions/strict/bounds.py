"""Rational bounds on the two run operators and the Newton iteration."""

from fractions import Fraction as Q

import numpy as np
import scipy.linalg as la
import points


def run_bound(a, b, eps, c, h, left, n=190):
    # A positive vector constant from n onward suffices for Schur's test.
    r, q = 1 / a, a / b
    k = eps**2 / (1 - r*r) - c*eps
    d, p, v = c*(c - eps), 4*(1 + eps - c), Q(0)
    if not left:
        k -= 2*eps*a*a
        d += (4 + 2*eps)*b*b
        p = -4*b*b
        v = 2*c*b
    k = max(k, Q(0))
    assert v >= 0 and h > 0
    t = (1 + r) / (1 - r)
    weights = [q*q*(1 - q**(2*i+4)) / (1 - q*q) for i in range(n + 1)]
    B = [h*h*w - d for w in weights]
    B[0] -= p

    # Propose a vector by a floating point solve.
    indices = np.arange(n + 1)
    gaps = np.abs(indices[:, None] - indices)
    K = float(k)*float(r)**gaps
    K[:, -1] /= float(1 - r)
    K[-1, -1] = float(k*t)
    K += float(v)*(gaps == 1)
    K[-1, -1] += float(v)
    z = la.solve(np.diag(list(map(float, B))) - K, np.ones(n + 1))

    # Check the rows exactly, bounding all rows i >= n by the last one.
    x = [Q(int(y*10**9)) for y in z]
    assert min(x) > 0
    right = [x[-1] / (1 - r)]
    for y in reversed(x[:-1]):
        right.append(y + r*right[-1])
    left_sum = 0
    for i, y in enumerate(x):
        upper = k*(left_sum + right[-1-i])
        upper += v*((x[i-1] if i else 0) + x[min(i+1, n)])
        if i == n:
            upper += k*x[-1]*r / (1 - r)
            # Row n has a left neighbor x[n-1]. Later rows have x[n].
            upper += v*max(x[-1] - x[-2], Q(0))
        assert y*B[i] > upper
        left_sum = r*(left_sum + y)


INVERSE = (700, 350)
CHANGES = ((".00070", ".00075"), (".001095", ".00115"))
RESIDUAL = "1.09e-8"


def constants():
    for row, changes, cap in zip(points.PARAMS, CHANGES, INVERSE, strict=True):
        _, beta, gamma, eta, delta, m, p, d = map(Q, row[:-1])
        assert 0 < m <= p and min(beta, gamma, eta, delta, d, row[-1]) > 0
        mu = gamma*m - eta*d*d*(1/m - 1/p)/4
        t = 1/Q(cap) + sum(map(Q, changes)) + eta*d/p
        assert mu > 0 and t*t < 4*mu*eta/p
    a, b = (Q(row[0]) for row in points.PARAMS)
    eps = Q(str(points.EPS))
    assert 1 < a < b and eps == Q(6383, 50000)
    assert 1/(2 + eps) == Q(50000, 106383) < Q(47, 100)

    u, v = Q("1.518"), Q("1.554")
    run_bound(a, b, eps, Q(".6"), u, True)
    run_bound(a, b, eps, Q(".6"), v, False)
    B, C = Q("3.12"), Q(37)
    assert b*(u + v) < B and b*b < C*C*a*(b-a)
    # The partial sum of exp(1) through order five exceeds 2.71.
    assert Q(163, 60) > Q("2.71")
    assert Q(".613")**2 * Q("2.71") * (a/b)**4 > 1
    assert Q(".868")**2 > 2*Q(".613")**2
    assert Q(".82")**2 > Q(2, 3)
    M, N = INVERSE
    assert M == 2*N
    steps = list(map(Q, (".31", ".117", ".030", ".0026", ".000022")))
    assert M*N*B*C*Q(RESIDUAL) < steps[0]
    for i, x in enumerate(steps[:-1]):
        m = 1 - Q(1, 2**(i+2))
        loss = 2*m*(x + Q(".82")*sum(steps[:i]))
        assert loss < 1 and Q(".868")*m*x*x < (1 - loss)*steps[i+1]
    assert sum(steps) + steps[-1] < Q(".46")
    assert Q(".868")*steps[-1] < Q(".08")/2
