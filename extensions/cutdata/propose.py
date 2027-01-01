"""Propose a three-vector certificate for each requested number of free bits."""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import argparse
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix, diags
from scipy.sparse.linalg import cg

SCALE = 1 << 96
UNIT = 1 << 112


def data(n):
    x = np.arange(1 << n)
    g = np.arange(n + 1)
    idx = x[:, None] ^ ((1 << g) % len(x))
    signs = 1.0 - 2 * (np.bitwise_count(x[:, None] % (1 << g)) % 2)
    entries = signs * np.c_[np.zeros(len(x)), (x[:, None] >> g[:-1]) % 2 * 2]
    entries[:, -1] -= signs[:, -1]

    def matrix(y):
        return csr_matrix(
            (y.ravel(), idx.ravel(), np.arange(0, (len(x) + 1) * (n + 1), n + 1)),
            shape=(len(x), len(x)),
        )

    return matrix(entries), matrix(signs)


def solve(m, b):
    a = m[1:, 1:]
    v, code = cg(a, b[1:], M=diags(1 / a.diagonal()), rtol=3e-15)
    if code:
        raise ArithmeticError(code)
    return np.r_[0.0, v]


def fixed(x):
    return np.frompyfunc(lambda q: int(round(q * UNIT)), 1, 1)(x)


def act(X, p, s, n):
    # X in bit order with bit 0 least significant
    u = X
    a = (p - s) * u
    for i in range(n - 1, -1, -1):
        r = 1 << i
        v = u.reshape(-1, 2, r)
        z = a.reshape(-1, 2, r)
        flip = v[:, 1].copy()
        if i + 1 < n:
            flip = flip[np.arange(len(flip)) ^ 1]
        l = z[:, 0] + p * v[:, 1]
        h = p * v[:, 0] - z[:, 1] - 2 * s * flip
        a = np.stack([l, h], axis=1).reshape(-1)
    return a


def find(n, t):
    D, G = data(n)
    C = D + t * G
    H = (C @ C).tocsr()
    H.eliminate_zeros()
    q = np.zeros(H.shape[0])
    q[0] = 1.0
    w = solve(H, -(H @ q)) + q
    for _ in range(2):
        w -= solve(H, H @ w)
    p = int(round(SCALE * t))
    W = fixed(w)
    # Two steps of residual refinement. All floating-point output is provisional.
    for _ in range(2):
        res = act(W, p, SCALE, n).astype(float) / float(UNIT * SCALE)
        g = G @ w
        delta = int(round(-(w @ res) / (w @ g) * SCALE))
        p += delta
        v = solve(H, -(C @ (res + (delta / float(SCALE)) * g)))
        W += fixed(v)
        w = W.astype(float) / float(UNIT)
    B = act(W, p, SCALE, n)
    # Improve the minimum of the two endpoint slopes by simultaneous row corrections.
    A = D + G
    g = G @ w
    a = np.zeros(len(w))
    u = D.multiply(D).sum(1).A1
    v = A.multiply(A).sum(1).A1
    for j in range(240):
        s = g + D @ a
        b = g + A @ a
        lam = np.minimum(s, b)
        if np.min(lam / w) > 0.3:
            break
        x = np.minimum(s - 0.5 * w, 0)
        y = np.minimum(b - 0.5 * w, 0)
        a -= 0.7 * (D @ (x / u) + A @ (y / v))
    assert j < 239
    Y = fixed(a)
    L = act(W, 1, 0, n) + np.minimum(act(Y, 0, 1, n), act(Y, 1, 1, n))
    m = int(min(L)) - 1
    assert m > 0
    d = int(max(abs(B))) // m + 1
    k = n + 1
    # Use a positive source on the complement of the vacuum.
    r = solve(H, np.ones(len(w))) * float(64 * k * k * d) / SCALE
    Z = fixed(r)
    h = act(Z, p, SCALE, n)
    h2 = act(h, p, SCALE, n)
    assert Z[0] == 0 and W[0] > 0 and min(Z) >= 0 and min(W - Z) >= 0 and max(W) <= UNIT
    assert (
        m <= UNIT and k * max(Z) < m and d * m > max(abs(B)) and d < p and p + d < SCALE
    )
    assert min(h2[1:]) > 18 * k * k * d * UNIT * SCALE
    return n, p, d, m, W, Y, Z


def save(dest, result):
    n, p, h, m, w, y, z = result
    with dest.open("wb") as f:
        for entry in (n, p, h, m):
            f.write(entry.to_bytes(16, "little"))
        for row in (w, y, z):
            f.write(b"".join(int(v).to_bytes(16, "little", signed=True) for v in row))


def initial(path):
    result = {}
    for line in path.read_text().splitlines():
        fields = line.split()
        if fields and fields[0] == "bits":
            result[int(fields[1])] = int(fields[fields.index("center") + 1]) / 1e16
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("sizes", nargs="+", type=int)
    parser.add_argument(
        "--centers",
        type=Path,
        default=Path(__file__).resolve().parent.parent / "localize" / "roots.log",
    )
    args = parser.parse_args()
    centers = initial(args.centers)
    args.dest.mkdir(parents=True, exist_ok=True)
    for n in args.sizes:
        if n not in centers:
            parser.error(f"No initial value for n={n}")
        destination = args.dest / f"cut{n}.bin"
        print(f"Proposing {destination}", flush=True)
        save(destination, find(n, centers[n]))


if __name__ == "__main__":
    main()
