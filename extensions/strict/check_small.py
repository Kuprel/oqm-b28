"""Direct checks of short words and of the binary64 matrix kernels."""

from functools import cache
from itertools import product
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

import verify
import matrix
import modes
import numpy as np


def words(left, r, eps):
    modes.configure(r, eps, left)

    @cache
    def letter(c, w):
        if c < 2:
            return int(w == (c,))
        if c == 2:
            return 0 if any(w) else r ** (-len(w))
        if c % 4 >= 2:
            return flip((c - 2,), w, False)
        x = modes.mode[c // 4 - 1]
        return prod(x[i] for i in w) if sum(w) % 2 == c % 4 else 0

    @cache
    def value(f, w):
        if not f:
            return int(not w)
        return sum(letter(f[0], w[:i]) * value(f[1:], w[i:]) for i in range(len(w) + 1))

    @cache
    def flip(f, w, virtual):
        # Evaluate the defining sum directly, without sections or a product rule.
        z = 0
        for j, i in enumerate(w):
            v = (*w[:j], 1-i, *w[j+1:])
            if left:
                bit = v[j-1] if j else int(virtual)
                sign = (-1) ** sum(v[:j])
            else:
                bit = v[j+1] if j+1 < len(v) else 0
                sign = (-1) ** sum(v[:j+1])
            z += sign * (eps + 2*bit) * value(f, v)
        return z

    def poly(d, w):
        return sum(s * value(f, w) for f, s in d.items())

    count = 0
    for f in modes.mult_basis(left):
        d = modes.charge(f, left)
        for k in range(7):
            for w in product((0, 1), repeat=k):
                assert flip(f, w, True) == poly(d, w), (f, w)
                if w:
                    assert value(f, w) == poly(modes.derivative(f, w[0], True), w[1:])
                    for t in (f, *d):
                        assert value(t, w) == poly(modes.derivative(t, w[-1]), w[:-1])
                count += 1
    return count


def kernels(lib):
    rng = np.random.default_rng(12766)
    sizes = (1, 6, 7, 8, 96, 97, 191, 193, 289, 2881)
    for n, k in zip(sizes, (1, 79, 80, 81, 95, 96, 97, 2879, 4096, 80), strict=True):
        m = max(1, n - n % 3)
        x, y = [rng.integers(-8, 9, (m, k)).astype(float) / 256 for _ in range(2)]
        # The dyadic products and sums here are exactly representable.
        C = np.zeros((n, n))
        matrix.tiles(lib, C, X=x, Y=y)
        assert np.array_equal(C[:m, :m], np.tril(x @ y.T))
        assert not np.any(C[m:, :]) and not np.any(C[:, m:])

        u = rng.integers(-4, 5, (n, 14)).astype(float) / 64
        A = 2 * np.eye(n) + u @ u.T
        # Give the proposal just the lower triangle.
        C = np.tril(A)
        diag = matrix.propose(C, width=128)
        assert np.array_equal(diag, A.diagonal())
        assert np.array_equal(np.triu(C, 1), np.triu(A, 1))
        err = matrix.tiles(lib, C, ref=diag)
        assert 0 < err < 1e-7
        if n <= 300:
            L = np.tril(C)
            assert np.linalg.norm(A - L @ L.T, np.inf) < err

        # Perturb each source of data independently.
        bad = diag.copy()
        bad[-1] += .001
        assert matrix.tiles(lib, C, ref=bad) > .001
        if n > 1:
            C[0, -1] += .001
            assert matrix.tiles(lib, C, ref=diag) > .001
            C[0, -1] = A[0, -1]
        C[-1, 0] += .001
        assert matrix.tiles(lib, C, ref=diag) > .001
        if n < 300:
            C[-1, 0] = np.nan
            assert np.isinf(matrix.tiles(lib, C, ref=diag))
    print("Checked rank updates, factors and corrupted inputs at", len(sizes), "sizes.")


if __name__ == "__main__":
    for r in verify.points.RADII:
        n = sum(words(left, r, verify.points.EPS) for left in (True, False))
        print("Checked", n, "word and multiplier pairs at", r)
    with TemporaryDirectory() as d:
        lib = Path(d) / "gram.so"
        verify.compile_checker(lib)
        kernels(lib)
