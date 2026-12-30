"""Check a structured matrix inequality using a rounded Gram factor."""

import ctypes as ct

import numpy as np
import scipy.linalg as la
from flint import arb


def gramcheck(C, L, lib):
    assert C.shape == L.shape == (len(C), len(C))
    h = ct.CDLL(str(lib))
    u = np.ctypeslib.ndpointer(dtype=np.float64, ndim=2, flags="C_CONTIGUOUS")
    h.discrepancy.argtypes = (ct.c_int, u, u)
    h.discrepancy.restype = ct.c_double
    return h.discrepancy(len(C), C, L)


def rounded(B):
    # The absolute floor only affects numbers that are negligible even after
    # multiplication by 1e7. This also checks closeness to the computed float.
    A = np.asarray(B, dtype=float)
    assert np.max(abs(A)) < 1.0e7
    for x, y in zip(B.flat, A.flat):
        if not (
            abs(arb(x) - arb(float(y))) < arb(float(abs(y))) * 2**-48 + arb("1e-26")
        ):
            raise ValueError(("conversion", x, y))
    return A


class Form:
    def __init__(self, idx, shift):
        self.idx = idx
        N = 0
        self.sl = []
        for i, j in idx:
            self.sl.append(slice(N, N + len(i)))
            N += len(i)
        assert 0 < N <= 60000 and 0.0 < shift < 1.0
        self.C = np.zeros((N, N))
        self.norm = 0.0
        self.stage = 0
        self.shift = shift

    def factors(self, x, y):
        x, y = rounded(x), rounded(y)
        assert x.size <= 60000 and y.size <= 60000
        self.norm += (np.sqrt(np.sum(x * x)) + 1.0e-90) * (
            np.sqrt(np.sum(y * y)) + 1.0e-90
        )
        self.stage += 1
        return x, y

    def tensor(self, i, j, x, y):
        if j > i:
            return
        x, y = self.factors(x, y)
        u, v = self.idx[i]
        s, t = self.idx[j]
        C = self.C[self.sl[i], self.sl[j]]
        for k in range(0, len(u), 100):
            m = slice(k, k + 100)
            C[m] += x[u[m, None], s] * y[v[m, None], t]

    def rank(self, x, y, full=False):
        x, y = self.factors(x, y)
        C = self.C if full else self.C[self.sl[0], self.sl[0]]
        for k in range(0, len(x), 100):
            C[k : k + 100] += x[k : k + 100, None] * y

    def check(self, lib):
        C = self.C
        n = len(C)
        C.flat[:: n + 1] -= self.shift
        assert self.stage < 800
        # Each summand is a product of two rounded factors. The Frobenius
        # error includes symmetrization of the lower triangle.
        budget = (1000.0 + self.norm) * 1.0e-12
        print("order", n, "terms", self.stage, "assembly bound", budget, flush=True)
        assert budget < self.shift
        L = np.ascontiguousarray(la.cholesky(C, lower=True, check_finite=True))
        d = gramcheck(C, L, lib)
        print("Gram error", d, flush=True)
        assert 0.0 <= d and 2 * (budget + d) < self.shift
