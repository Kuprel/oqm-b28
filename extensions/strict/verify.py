"""Verify the zero-density point alpha = 50000/106383."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Run Python without -O so that all assertions are checked")
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
os.environ["NUMPY_MADVISE_HUGEPAGE"] = "0"

import numpy as np
from flint import arb, ctx

ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT), str(ROOT.parent / "corrected"), str(ROOT.parent / "renewal")]
import bounds
import points
import residual

ENDS = ("lower", "upper")


def read(name, size, small):
    with np.load(ROOT / (name + ".npz"), allow_pickle=False) as f:
        z = dict(f)
    for key, x in z.items():
        dtype = np.int8 if key in ("s", "s0") else np.float64
        assert x.dtype == dtype and np.isfinite(x).all()
    assert z["s0" if small else "s"].shape == (size,)
    w = residual.data(z, arb(points.EPS), small=small)
    return z, w


def series(V):
    z, W = read("series", 635, False)
    b = arb(points.RADII[1])
    residual.stable(W[1], b)
    print("Verified stability of the main series at", points.RADII[1], flush=True)
    for j, v in enumerate(V):
        g = {k[1:]: x for k, x in z.items() if k.startswith(str(j))}
        points.changes(g, W, v, j, bounds.CHANGES[j])
    q = residual.residual(W, b, arb(points.EPS))
    print("Residual at most", q.upper(), flush=True)
    assert q < arb(bounds.RESIDUAL)


def compile_checker(path):
    subprocess.run(
        [
            "cc", "-std=c11", "-O3", "-mavx2", "-mfma", "-fPIC", "-shared",
            "-fno-fast-math", "-o", str(path), str(ROOT / "gram.c"), "-lm",
        ],
        check=True,
    )


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=(*ENDS, "series"))
    only = parser.parse_args().only
    ctx.prec = 192
    ctx.threads = 1
    bounds.constants()
    print("Verified the rational bounds on the run operators and Newton steps", flush=True)
    V = []
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp) / "gram.so"
        if only != "series":
            compile_checker(lib)
        for j, name in enumerate(ENDS):
            if only in (None, name, "series"):
                z, v = read(name, (45, 40)[j], True)
                residual.stable(v[1], arb(points.RADII[j]))
                print("Verified stability of", name, "series at", points.RADII[j], flush=True)
                V.append(v)
                if only in (None, name):
                    points.endpoint(z, j, lib)
    if only in (None, "series"):
        series(V)
    if only:
        print("Completed", only, "checks. The proof requires all three parts.")
    else:
        print("Verified all inequalities at epsilon = 6383/50000, alpha = 50000/106383.")


if __name__ == "__main__":
    run()
