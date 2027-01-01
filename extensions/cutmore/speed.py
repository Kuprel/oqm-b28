"""Generate a possible witness using a matrix-free cut. Check separately."""
from pathlib import Path
import ctypes as ct
import os
import subprocess
import tempfile
import sys
import time
import numpy as np
from scipy.sparse.linalg import cg, LinearOperator

def compile_kernel():
    with tempfile.TemporaryDirectory() as folder:
        source = Path(__file__).with_name("kernel.cpp")
        library = Path(folder) / "kernel.so"
        subprocess.run([os.environ.get("CXX", "g++"), "-march=native", "-O3",
                        "-Wall", "-std=c++17", "-fPIC", "-shared", "-fwrapv",
                        "-o", str(library), str(source)], check=True)
        return ct.CDLL(str(library))


lib = compile_kernel()
SCALE = 1 << 96
UNIT = 1 << 112
fixed = np.dtype("V16")
clock = time.monotonic()


def report(*data):
    print(f"{time.monotonic()-clock:.2f}", *data, flush=True)


def call(name, *args):
    return getattr(lib, name)(*(ct.c_void_p(x.ctypes.data) if isinstance(x, np.ndarray)
                               else ct.c_double(x) if isinstance(x, float)
                               else ct.c_int(x) for x in args))


def integer(x):
    return int.from_bytes(x.tobytes(), "little", signed=True)


def quantize(a, w=None):
    if w is None:
        w = np.empty(len(a), dtype=fixed)
        add = 0
    else:
        add = 1
    assert call("fixed", len(a), a, w, add) == 0
    return w


def rounded(w):
    a = np.empty(len(w))
    call("as_double", len(w), w, a)
    return a


def cut(n, w):
    x, y = np.empty_like(w), np.empty_like(w)
    call("cut128" if w.dtype == fixed else "cut64", n, w, x, y)
    return x, y


def residual(n, w, p, final=False):
    g, d = cut(n, w)
    out, peak = np.empty(len(w)), np.empty(1, dtype=fixed)
    info = call("residual", len(w), g, d, np.frombuffer(p.to_bytes(16, "little"), dtype=fixed),
                out, peak)
    if final:
        assert info == 0
    return out, integer(peak)


class System:
    def __init__(self, n, t):
        self.n, self.t = n, float(t)
        self.d = 1 << n
        self.diag = np.empty(self.d)
        call("diagonal", n, self.t, self.diag)
        self.inv = 1 / self.diag
        self.inv[0] = 0.
        self.count = 0
        shape = (self.d, self.d)
        self.mat = LinearOperator(shape, matvec=self.pinned, dtype=float)
        self.pre = LinearOperator(shape, matvec=lambda x: self.inv*x, dtype=float)

    def square(self, x):
        y = np.empty_like(x)
        call("square", self.n, self.t, x, self.diag, y)
        return y

    def pinned(self, x):
        self.count += 1
        y = self.square(x)
        y[0] = 0.
        return y

    def solve(self, b):
        b[0] = 0.
        self.count = 0
        y, info = cg(self.mat, b, M=self.pre, rtol=4.e-15, maxiter=1500)
        assert info == 0
        report("solve", self.count, np.linalg.norm(y))
        return y


def slopes(n, w):
    g, _ = cut(n, w)
    a = np.zeros(len(w))
    u, v = np.empty_like(w), np.empty_like(w)
    call("norms", n, u, v)
    for j in range(240):
        g1, d1 = cut(n, a)
        y = g + d1
        z = y + g1
        low = np.min(np.minimum(y, z) / w)
        if j % 25 == 0 or low > .3:
            report("slope", j, low)
        if low > .3:
            return quantize(a)
        x = np.minimum(y - 0.5*w, 0) / u
        y = np.minimum(z - 0.5*w, 0) / v
        g2, d2 = cut(n, y)
        a -= .7 * (cut(n, x)[1] + g2 + d2)
    raise ArithmeticError("slope limit")


def find(n, t):
    report("proposing", n, t)
    system = System(n, t)
    q = np.zeros(1 << n)
    q[0] = 1.
    w = system.solve(-system.square(q)) + q
    for _ in range(2):
        w -= system.solve(system.square(w))
    p = round(SCALE*t)
    W = quantize(w)
    for _ in range(2):
        res = residual(n, W, p)[0]
        g, _ = cut(n, w)
        delta = round(-(w @ res)/(w @ g)*SCALE)
        p += delta
        report("refine", delta, p, np.linalg.norm(res))
        x, y = cut(n, res + (delta / SCALE)*g)
        quantize(system.solve(-(t*x+y)), W)
        w = rounded(W)
    peak = residual(n, W, p, final=True)[1]
    del g, x, y, res
    Y = slopes(n, w)
    m = np.empty(1, dtype=fixed)
    g1, d1 = cut(n, Y)
    call("minimum", len(w), cut(n, W)[0], d1, g1, m)
    del g1, d1
    m = integer(m)-1
    assert 0 < m <= UNIT
    h = peak//m + 1
    report("mass", m, "width", h, "peak", peak, "vacuum", w[0])
    radius = system.solve(np.ones(len(w))) * (64*(n+1)**2*h/SCALE)
    assert radius[0] == 0. and np.min(radius) >= 0. and np.min(w-radius) >= 0.
    assert np.max(radius)*(n+1)*UNIT < m
    Z = quantize(radius)
    return (n, p, h, m), (W, Y, Z)


def save(path, result):
    header, arrays = result
    with path.open("xb") as f:
        for entry in header:
            f.write(entry.to_bytes(16, "little", signed=True))
        for a in arrays:
            a.tofile(f)
    report("written", header)


if __name__ == "__main__":
    n = int(sys.argv[1])
    t = float(sys.argv[2])
    save(Path(sys.argv[3]), find(n, t))
