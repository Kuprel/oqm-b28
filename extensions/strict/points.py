"""Two independent end estimates for the derivative at epsilon = 0.12766."""

from fractions import Fraction as Q
import numpy as np
from flint import arb, fmpq

import boundary
import edges
import gain
import residual
from symbols import rational
from storage import checked

EPS = fmpq(6383, 50000)
# radius, beta, gamma, eta, delta, lower and upper bounds on U, overlap, penalty
PARAMS = (
    ("1.0125", ".32015", ".009", ".00068", ".00014", ".54", "1.48", ".15", 5000),
    ("1.01325", ".3105", ".0165", ".00112", ".0002", ".55", "1.48", ".01", 5100),
)


def exact(s):
    return fmpq(*Q(s).as_integer_ratio())


RADII = tuple(exact(row[0]) for row in PARAMS)


def sides(z, j):
    W = tuple(rational(z[t]) for t in ("a0", "T0", "b0")) + (z["s0"].astype(int),)
    r, beta, gamma, eta, delta, m, p, d = map(exact, PARAMS[j][:-1])
    l = edges.shift(edges.make(W, r, EPS, True, rational(z["Y"])), eta)
    h = edges.make(W, r, EPS, False, rational(z["P"]))

    def check(o, T, k):
        return checked(o, T, z[k + "J"], z[k + "D"])

    a = check(l, l.q + beta * l.y - gamma * np.outer(l.v, l.v), "l")
    b = check(h, h.y + h.q * (1 / beta) - delta * np.outer(h.v, h.v), "r")
    u = edges.restrict(h)
    v = np.outer(u.v, u.v)
    check(u, u.y - v * m, "lo")
    check(u, v * p - u.y, "hi")
    print("Verified four storage inequalities at", r, flush=True)
    D = rational(z["D"])
    boundary.overlap(l, h, D, d)
    print("Verified the overlap estimate at", r, flush=True)
    ends = boundary.end(l, h, a, b), boundary.end(h, l, b, a)
    print("Computed all crossing terms at", r, flush=True)
    return (l, h), a, b, r, EPS, ends, D


def endpoint(z, j, lib):
    inp = sides(z, j)
    for s in [1, -1]:
        print("Checking", ("even" if s == 1 else "odd"), "inputs", flush=True)
        f = boundary.assemble(*inp, s, tau=PARAMS[j][-1], shift=.000006)
        f.check(lib)
        del f
    print("Verified both boundary forms at", RADII[j], flush=True)


def changes(z, W, V, j, limits):
    w = residual.join(W, V)
    for left, h in zip((True, False), limits):
        data = gain.dynamics(w, arb(RADII[j]), arb(EPS), left)
        prefix = "gain" + str(int(left))
        gain.certify(
            data, arb(h), [z[prefix + str(i)] for i in range(len(data[-1]))]
        )
        print(("Left" if left else "Right"), "change at", RADII[j], "at most", h, flush=True)
