"""Assemble and check a dense real form, using one array for both triangles."""

from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
import os

import numpy as np
import scipy.linalg as la
from definite import Form as TensorForm, rounded

WORKERS = int(os.environ.get("B28_WORKERS", "3"))
assert 1 <= WORKERS <= 16


def tiles(lib, C, ref=None, X=None, Y=None):
    """Accumulate a rank update or check a proposed factor against the upper triangle."""
    library = ct.CDLL(str(lib))
    row = np.ctypeslib.ndpointer(dtype=np.float64, ndim=1, flags="C_CONTIGUOUS")
    mat = np.ctypeslib.ndpointer(dtype=np.float64, ndim=2, flags="C_CONTIGUOUS")
    library.tiles.argtypes = [ct.c_int] * 5 + [mat, row, mat, mat, row]
    library.tiles.restype = ct.c_int
    library.discrepancy.argtypes = [ct.c_int, ct.c_int, mat, mat]
    library.discrepancy.restype = ct.c_double
    n = len(C)
    assert C.shape == (n, n)
    err = np.zeros((WORKERS, n))
    gram = ref is not None
    if gram:
        assert ref.shape == (n,)
        m, k = n, 0
        X = Y = np.zeros((1, 1))
    else:
        m, k = X.shape
        assert Y.shape == X.shape and 1 <= k <= 4096
        ref = np.zeros(1)

    def part(i):
        assert library.tiles(n, m, k, i, WORKERS, C, ref, X, Y, err[i]) == 1

    with ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(part, range(WORKERS)))
    if gram:
        return library.discrepancy(n, WORKERS, C, err)


def propose(C, width=768):
    """Keep a reference copy above the diagonal, then fill only the lower triangle."""
    n = len(C)
    diag = C.diagonal().copy()
    for i in range(0, n, 128):
        j = min(n, i + 128)
        for p in range(i, j):
            C[p, p + 1 : j] = C[p + 1 : j, p]
        C[i:j, j:] = C[j:, i:j].T
    with ThreadPoolExecutor(WORKERS) as pool:
        for j in range(0, n, width):
            k = min(j + width, n)
            U = C[j:k, :j]
            G = C[j:k, j:k] - U @ U.T
            L = la.cholesky(G, lower=True, check_finite=True)
            for p in range(k - j):
                C[j + p, j : j + p + 1] = L[p, : p + 1]

            def solve(i):
                rows = slice(i, i + width)
                B = C[rows, j:k] - C[rows, :j] @ U.T
                C[rows, j:k] = la.solve_triangular(L, B.T, lower=True).T

            list(pool.map(solve, range(k, n, width)))
    return diag


class Form(TensorForm):
    def __init__(self, idx, shift):
        self.idx = idx
        n = 0
        self.sl = []
        for i, j in idx:
            self.sl.append(slice(n, n + len(i)))
            n += len(i)
        assert 0 < n <= 96000 and 0.0 < shift < 1.0
        self.C = np.zeros((n, n))
        self.shift = shift
        self.tensor_norm = self.rank_norm = 0.0
        self.count = self.tensors = 0
        self.rows = [[], []]

    def factors(self, x, y, rank=False):
        x, y = rounded(x), rounded(y)
        assert x.size <= 96000 and y.size <= 96000
        z = (np.sqrt(np.sum(x * x)) + 1.0e-90) * (np.sqrt(np.sum(y * y)) + 1.0e-90)
        if rank:
            self.rank_norm += z
        else:
            self.tensor_norm += z
            self.tensors += 1
        self.count += 1
        return x, y

    def rank(self, x, y, full=False):
        x, y = self.factors(x, y, True)
        if np.any(x) and np.any(y):
            self.rows[int(full)].append((x, y))

    def check(self, lib):
        C = self.C
        n = len(C)
        assert self.count <= 4096 and self.tensors <= 20
        budget = 2.0e-9 + self.tensor_norm * 3.5e-14 + self.rank_norm * 8.0e-14
        print("order", n, "terms", self.count, "assembly bound", budget, flush=True)
        assert budget < self.shift
        for group in self.rows:
            if group:
                X, Y = [np.ascontiguousarray(np.column_stack(w)) for w in zip(*group)]
                group.clear()
                tiles(lib, C, X=X, Y=Y)
                del X, Y
        C.flat[:: n + 1] -= self.shift
        print("Checking the proposed factor", flush=True)
        diag = propose(C)
        d = tiles(lib, C, ref=diag)
        print("Gram error", d, flush=True)
        assert 0.0 <= d and 1.05 * (budget + d) < self.shift
