"""Match both archived output lines at each requested size."""

import argparse
import contextlib
import io
import numpy as np
from pathlib import Path
from quick import checked, compile_exact

ROOT = Path(__file__).resolve().parent.parent


def reference(n):
    if 2 <= n <= 20:
        logs = [ROOT / "cutdata/verification.log", ROOT / "cutlocal/verified.log"]
    elif 21 <= n <= 25:
        name = ["cutnext", "cutplus", "cutstep", "cutmore", "cutreach"][n-21]
        logs = [ROOT / name / "records/replay.log"]
    else:
        raise ValueError("reference records cover 2 through 25 free bits")
    lines = [line for p in logs for line in p.read_text().splitlines()
             if line.startswith(f"n={n} ") and " sha256=" in line and line.endswith(" PASS")]
    if len(lines) != 2:
        raise ValueError(f"missing reference for {n}")
    return lines


def compare(lib, n, folder):
    files = [folder / f"cut{n}-{tag}.bin" for tag in "wyz"]
    if all(f.is_file() for f in files):
        data = b"".join(f.read_bytes() for f in files)
    else:
        data = np.memmap(folder / f"cut{n}.bin", mode="r", dtype=np.uint8)
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        checked(lib, data)
    if out.getvalue().splitlines() != reference(n):
        raise ValueError(f"record mismatch for {n}, check the certificate hash")
    print(out.getvalue(), end="", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("sizes", nargs="+", type=int)
    args = parser.parse_args()
    lib = compile_exact()
    for n in args.sizes:
        compare(lib, n, args.folder)


if __name__ == "__main__":
    main()
