"""Test conditional charges using verified cut enclosures."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
EXT = HERE.parent
LARGE = dict(enumerate(("cutnext", "cutplus", "cutstep", "cutmore", "cutreach"), 21))
ENV = {**os.environ, "OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1",
       "MKL_NUM_THREADS": "1", "NUMEXPR_NUM_THREADS": "1"}


def files(folder, n):
    if n in LARGE:
        return [folder / f"cut{n}-{a}.bin" for a in "wyz"]
    return [folder / f"cut{n}.bin"]


def digest(paths):
    h = hashlib.sha256()
    for path in paths:
        with path.open("rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""):
                h.update(block)
    return h.hexdigest()


def recorded(n):
    log = (EXT / LARGE[n] / "records" / "replay.log" if n in LARGE
           else EXT / "cutdata" / "verification.log")
    hashes = set(re.findall(rf"^n={n} p=\d+ h=\d+ m=\d+ sha256=([0-9a-f]{{64}}) PASS$",
                            log.read_text(), re.MULTILINE))
    if len(hashes) != 1:
        raise ValueError(f"missing or inconsistent record for n={n}")
    return hashes.pop()


def generate(n, folder):
    def python(*args):
        subprocess.run([sys.executable, "-B", *args], check=True, env=ENV,
                       stdout=sys.stderr)
    if n in LARGE:
        python(EXT / LARGE[n] / "prepare.py", folder)
    else:
        for stage in ("propose", "verify"):
            python(EXT / "cutdata" / (stage + ".py"), folder, str(n))
    return files(folder, n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path,
                        help="reuse checked files only on exact hash match with the root records")
    parser.add_argument("--basis", action="store_true", help="check partial Walsh rotations")
    parser.add_argument("sizes", nargs="*", type=int)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as base:
        target = "basis" if args.basis else "sector"
        exe = Path(base) / target
        subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        "-fsanitize=undefined", "-fno-sanitize-recover=all",
                        str(HERE / (target + ".cpp")), "-o", exe], check=True)
        for n in args.sizes or range(2, 26):
            if not 2 <= n <= 25:
                raise ValueError(f"unsupported size {n}")
            with tempfile.TemporaryDirectory(dir=base) as temp:
                if args.data is None:
                    paths = generate(n, Path(temp))
                else:
                    paths = files(args.data / LARGE.get(n, "cutdata/box"), n)
                    if digest(paths) != recorded(n):
                        raise ValueError(f"unverified input for n={n}")
                subprocess.run([exe, str(n), *paths[::2]], check=True)


if __name__ == "__main__":
    main()
