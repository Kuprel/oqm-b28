"""Check exact cut and local sign inequalities on a three-vector certificate."""
from pathlib import Path
import ctypes
import hashlib
import os
import subprocess
import tempfile


def compile_exact(*, trap=False):
    compiler = os.environ.get("B28_CLANG", "clang")
    with tempfile.TemporaryDirectory() as d:
        library = Path(d) / "exact.so"
        source = Path(__file__).with_name("exact.c")
        flags = ["-fsanitize=undefined", "-fsanitize-trap=all"] if trap else []
        subprocess.run([compiler, *flags, "-O3", "-Wall", "-std=c2x", "-fPIC",
                        "-shared",
                        "-Wno-gcc-install-dir-libstdcxx", str(source),
                        "-o", str(library)], check=True)
        return ctypes.CDLL(str(library))


def checked(lib, data, verbose=True):
    import numpy as np
    if len(data) < 64:
        raise ValueError("header too short")
    n, p, h, m = (int.from_bytes(data[i:i+16], "little", signed=True)
                  for i in range(0, 64, 16))
    if not 2 <= n <= 26 or len(data) != 64 + (48 << n):
        raise ValueError("invalid dimension or payload size")
    digest = hashlib.sha256(data).hexdigest()
    a = np.frombuffer(data, dtype="V16")
    if a.ctypes.data % 16:
        a = a.copy()
    if a.ctypes.data % 16:
        raise ValueError("unaligned data")
    words = ctypes.c_void_p(a.ctypes.data)
    info = (ctypes.c_int * 3)()
    err = lib.verify_grid(n, words, info)
    if err:
        raise ValueError(f"integer check {err} at coordinate {info[0]}")
    if verbose:
        print(f"n={n} p={p} h={h} m={m} sha256={digest} PASS", flush=True)
    err = lib.local_signs(n, words, info)
    if err:
        raise ValueError(f"local sign check {err} at {info[:2]}")
    rows, flips, mass = info
    if verbose:
        print(f"n={n} slices={rows} flips={flips} occupied={mass} sha256={digest} PASS",
              flush=True)
    return rows, flips, mass


def main():
    import argparse
    import numpy as np
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    args = parser.parse_args()
    lib = compile_exact()
    for path in args.files:
        checked(lib, np.memmap(path, mode="r", dtype=np.uint8))


if __name__ == "__main__":
    main()
