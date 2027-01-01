"""Assemble the cut square directly, avoiding the dense intermediate pattern."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cutdata"))
from propose import SCALE, UNIT, act, csr_matrix, data, fixed, np, solve


def square(n, t):
    size = 1 << n
    columns = np.empty((size, n+1), dtype=np.int32)
    values = np.empty((size, n+1))
    x = np.arange(size, dtype=np.int32)
    columns[:, 0] = x
    values[:, 0] = (1+(n+1)*t*t + 4*(1+t)*np.bitwise_count(x % (size//2))
                    - 2*t*(1-2*(x >> (n-1))))
    for i in range(n):
        columns[:, i+1] = x ^ ((3 << i) % size)
        values[:, i+1] = -2*t - 4*(((x << 1) >> i) & 1)
    H = csr_matrix((values.ravel(), columns.ravel(),
                    np.arange(size+1, dtype=np.int32)*(n+1)), shape=(size, size))
    H.sort_indices()
    return H


def find(n, t):
    D, G = data(n)
    C = D + t * G
    H = square(n, t)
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
    del C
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
    del D, G, A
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
