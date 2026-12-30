"""Compare the finite forms with direct contractions on short inputs.

This optional regression test uses binary64 arithmetic without enclosures.
For the direct value, sum over all output words, even though the input has
finite support. The second value comes from the matrix assembly code with
a different backend that evaluates the quadratic forms on selected inputs.
Run this script in its own process. It changes the arithmetic backend of
boundary for the duration of the test.
"""

import verify
from types import SimpleNamespace
from functools import cache
from itertools import product
import scipy.linalg as la
import numpy as np
from flint import ctx
import points, boundary as b, edges as ed, storage
from symbols import rational


def fl(v):
    return np.asarray(v, dtype=float)


def numeric(o):
    return SimpleNamespace(
        **{k: (fl(v) if isinstance(v, np.ndarray) else v) for k, v in vars(o).items()}
    )


def patch():
    # Use ordinary floats for the independent diagnostic.
    def small(o):
        i = [o.h.index(t) for t in o.multiplier]
        E = np.eye(len(o.b))[i]
        return SimpleNamespace(A=o.A[:, i][:, :, i], b=o.b[i], y=o.y[i][:, i], E=E)

    b.tiny = small
    b.gram = lambda o: la.solve(
        np.eye(len(o.b) ** 2) - sum(np.kron(a, a) for a in o.A), np.kron(o.b, o.b)
    ).reshape(len(o.b), -1)
    b.arr, b.dot, b.inv, b.eye = np.asarray, np.matmul, la.inv, np.eye
    b.zeros = lambda *z: np.zeros(z)
    b.fmpq = lambda x, y: x / y


def definitions(j):
    ctx.prec = 192
    ctx.threads = 1
    size = (45, 40)[j]
    z, _ = verify.read(verify.ENDS[j], size, True)
    W = tuple(rational(z[t]) for t in ("a0", "T0", "b0")) + (z["s0"].astype(int),)
    row = points.PARAMS[j]
    r, beta, gamma, eta, delta = map(points.exact, row[:5])
    e = points.EPS
    lf = ed.shift(ed.make(W, r, e, True, rational(z["Y"])), eta)
    rh = ed.make(W, r, e, False, rational(z["P"]))
    full = []
    families = []
    for o, k, K in [
        (lf, "l", lf.q + beta * lf.y - gamma * np.outer(lf.v, lf.v)),
        (rh, "r", rh.y + rh.q / beta - delta * np.outer(rh.v, rh.v)),
    ]:
        a = storage.geometry(o, rational(z[k + "J"]))
        a.D = z[k + "D"]
        a.K = storage.dot(a.J.T, storage.dot(K, a.J))
        a = numeric(a)
        full.append(a)
        u, M, parts, _ = ed.joint(W, r, e, o.left)
        families.append((fl(u), fl(M), [(key, fl(val)) for key, val in parts]))
    lf = numeric(lf)
    rh = numeric(rh)
    lf.eta = float(lf.eta)
    S = (lf, rh)
    l, h = full
    patch()
    x = b.tiny(lf)
    y = b.tiny(rh)
    # Include the shift as an extra output representation with input multipliers.
    families.append(
        (x.b, x.A.transpose(0, 2, 1), [(i, -lf.eta * x.y[:, i]) for i in range(len(x.b))])
    )
    return S, l, h, x, y, z["D"], float(r), float(beta), float(e), families


def col(o, w):
    v = o.b
    for i in w:
        v = o.A[i] @ v
    return v


def both(p, q, x):
    # Unmodified multiplier coordinates for all middle words including lambda.
    out = {}
    for w, t in x.items():
        for i in range(len(w) + 1):
            for j in range(i, len(w) + 1):
                z = w[i:j]
                if z not in out:
                    out[z] = np.zeros((len(p.b), len(q.b)))
                out[z] += t * np.outer(col(p, w[:i]), col(q, w[j:][::-1]))
    return out


def coefficient(p, q, K, w):
    return sum(
        col(p, w[:i]) @ K[w[i:j]] @ col(q, w[j:][::-1])
        for i in range(len(w) + 1)
        for j in range(i, len(w) + 1)
        if w[i:j] in K
    )


def start(p, q, rep):
    # A multiplier output has the form sum p(v)^T K[w] q(u) |v w reverse(u)>.
    # A substitution output has the form sum a M[f] d[z] |f z>.
    # Separate the ways the finite word z can cross the two moving cuts.
    a, M, parts = rep
    # H = sum_v p(v) a M_v. R solves the sum over the whole opposite tail.
    H = la.solve(
        np.eye(len(a) * len(p.b)) - sum(np.kron(x, m.T) for x, m in zip(p.A, M)), np.kron(p.b, a)
    ).reshape(len(p.b), -1)
    R = la.lu_factor(np.eye(len(a) * len(q.b)) - sum(np.kron(x, m) for x, m in zip(q.A, M)))

    @cache
    def evalrow(w):
        P = H
        for c in w:
            P = P @ M[c]
        return P

    def contribution(v, K, r):
        def input_coeff(w, key):
            if isinstance(key, int):
                return col(p, w)[key]
            if not key:
                return int(not w)
            if key == (1,):
                return int(w == key)
            if key == (2,):
                return 0 if any(w) else r ** (-len(w))
            assert key == (2, 1)
            return r ** (1 - len(w)) if w and w[-1] and not any(w[:-1]) else 0.0

        data = {}
        for w, t in v.items():
            for i in range(len(w) + 1):
                z = w[i:]
                if z not in data:
                    data[z] = np.zeros(len(a))
                data[z] += t * sum(input_coeff(w[:i], k) * c for k, c in parts)
        val = 0.0
        for z, d in data.items():
            if not np.any(d):
                continue
            tail = la.lu_solve(R, np.kron(col(q, z[::-1]), d)).reshape(len(q.b), len(a))
            for w, k in K.items():
                # Match v w reverse(u) to f z. First z is inside reverse(u).
                val += np.sum(k * (evalrow(w) @ tail.T))
                for l in range(1, len(z) + 1):
                    # z extends beyond the opposite end.
                    if l <= len(w):
                        if w[-l:] != z[:l]:
                            continue
                        mat = evalrow(w[:-l])
                    else:
                        if w and z[l - len(w) : l] != w:
                            continue
                        mat = H
                        for c in z[: l - len(w)]:
                            mat = p.A[c] @ mat
                    val += (mat @ d) @ k @ col(q, z[l:][::-1])
        return val, a @ data[()]

    return contribution


def direct(S, p, q, rep, D, r, e, v, s):
    K0 = both(p, q, v)
    K = {w: p.y @ z @ q.y.T for w, z in K0.items()}
    I = b.indices(*S, s)
    J = b.indices(*S, -s)
    K[()][J] += (D if s == 1 else D.T) @ K0[()][I]

    def M(w):
        return coefficient(p, q, K, w)

    charge = 0.0
    for w, t in v.items():
        for i, c in enumerate(w):
            u = (*w[:i], 1 - c, *w[i + 1 :])
            charge += t * M(u) * (-1) ** sum(w[:i]) * (e + 2 * (w[i - 1] if i else 1))
    left, x = rep[0](v, K, r)
    right, y = rep[1]({w[::-1]: t for w, t in v.items()}, {w[::-1]: k.T for w, k in K.items()}, r)
    shift, z = rep[2](v, K, r)
    return (
        charge
        + left
        + s * right
        + shift
        - M(()) * (x + s * y + z)
        + int(s == -1) * sum(M(w) ** 2 for w in b.TEST_WORDS)
    )


def vm(M, x, y):
    return np.einsum("kij,kij->k", M, (x @ M) @ y.T)


def check(j):
    S, l, h, p, q, D, r, beta, e, fams = definitions(j)
    L = b.end(*S, l, h)
    R = b.end(*S[::-1], h, l)
    reps = start(p, q, fams[0]), start(q, p, fams[1]), start(p, q, fams[2])
    tests = np.random.default_rng(63472)
    for s in [1, -1]:
        # Test on single words and vectors mixing different lengths.
        words = [w for k in range(1, 6) for w in product([0, 1], repeat=k) if (-1) ** sum(w) == s]
        vec = [{w: 1.0} for w in words if len(w) <= 2]
        for i in range(7):
            y = tests.normal(size=len(words))
            y /= la.norm(y)
            vec.append(dict(zip(words, y)))
        directval = np.array([direct(S, p, q, reps, D, r, e, v, s) for v in vec])
        left = [both(l, h, v) for v in vec]
        zero = np.zeros_like(left[0][()])

        def coords(w):
            return np.stack([Q.get(w, zero) for Q in left])

        # Reconstruct K diamond H. Remove the three contact forms already
        # present in assemble, then add all of assemble, including the
        # projection, five squares and finite-rank correction.
        val = np.zeros(len(vec))
        for w in set().union(*(v.keys() for v in left)):
            X = coords(w)
            val += vm(X, l.q, h.y) + s * vm(X, l.y, h.q)
        mats = coords(()), coords((0,)), coords((1,))
        K = h.K if s > 0 else h.K * h.S * h.S[:, None]
        H = h.D if s > 0 else h.D * h.S * h.S[:, None]
        val -= vm(mats[0], l.K, H) + vm(mats[0], l.D, K - H)
        for u in mats[1:]:
            val -= vm(u, l.D, H)

        class Sample:
            def __init__(self, ix, shift):
                self.parts = [m[:, i, j] for m, (i, j) in zip(mats, ix)]
                self.full = np.concatenate(self.parts, axis=1)

            def rank(self, x, y, full=False):
                f = self.full if full else self.parts[0]
                val[:] += (f @ x) * (f @ y)

            def tensor(self, i, j, x, y):
                val[:] += (1 if i == j else 2) * np.sum(
                    mats[i] * ((x @ mats[j]) @ y.T), axis=(1, 2)
                )

        b.Form = Sample
        b.assemble(S, l, h, r, e, (L, R), D, s, 5300, 0.0)
        print(
            "Radius",
            r,
            "parity",
            s,
            "inputs",
            len(vec),
            "largest difference",
            np.max(abs(directval - val)),
            flush=True,
        )
        assert np.max(abs(directval - val)) < 1.0e-8


if __name__ == "__main__":
    check(0)
    check(1)
