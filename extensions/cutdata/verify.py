"""Check each binary certificate using the signed cut entries and integer arithmetic."""

import argparse
import hashlib
from pathlib import Path

SCALE = 1 << 96
UNIT = 1 << 112


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    raw = path.read_bytes()
    require(len(raw) >= 64, "short header")
    n, p, h, m = [int.from_bytes(raw[j : j + 16], "little") for j in range(0, 64, 16)]
    require(2 <= n <= 30 and len(raw) == 64 + 48 * (1 << n), "bad dimension")
    stride = 16 << n

    def load(offset):
        return [
            int.from_bytes(raw[i : i + 16], "little", signed=True)
            for i in range(offset, offset + stride, 16)
        ]

    return (
        n,
        p,
        h,
        m,
        *(load(64 + k * stride) for k in range(3)),
        hashlib.sha256(raw).hexdigest(),
    )


def apply(n, vector, p, L):
    """Apply pG + L D_0 in the bit basis. Coordinate zero is the vacuum."""
    result = []
    for x in range(1 << n):
        value = 0
        coeff = p
        sign = 1
        for j in range(n):
            bit = 1 << j
            value += sign * coeff * vector[x ^ bit]
            coeff = p
            if x & bit:
                sign = -sign
                coeff += 2 * L
        result.append(value + sign * (coeff - L) * vector[x])
    return result


def verify(path):
    n, p, h, m, w, y, z, digest = read(path)
    N = n + 1
    require(0 < h <= p and p + h <= SCALE and 0 < m <= UNIT, "scalar bounds")
    require(w[0] > 0 and z[0] == 0, "vacuum")
    require(all(0 <= b <= a <= UNIT and N * b < m for a, b in zip(w, z)), "box")
    g = apply(n, w, 1, 0)
    for s in (0, 1):
        require(all(a + b >= m for a, b in zip(g, apply(n, y, s, 1))), "slope")
    del g, y
    require(all(abs(a) < h * m for a in apply(n, w, p, SCALE)), "residual")
    del w
    threshold = 18 * N * N * h * SCALE * UNIT
    gap = apply(n, apply(n, z, p, SCALE), p, SCALE)
    require(all(gap[i] > threshold for i in range(1, len(gap))), "barrier")
    print(f"n={n} p={p} h={h} m={m} sha256={digest} PASS", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("sizes", nargs="+", type=int)
    args = parser.parse_args()
    for n in args.sizes:
        path = args.directory / f"cut{n}.bin"
        with path.open("rb") as f:
            require(int.from_bytes(f.read(16), "little") == n, "filename mismatch")
        verify(path)


if __name__ == "__main__":
    main()
