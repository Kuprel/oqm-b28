"""Check polynomial sources, with integers only. Run from the B28 directory."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def read(p_file, v_file, n):
    m = 1 << n
    with p_file.open("rb") as f:
        p = [int(line) for line in f]
    check(len(p) == m + 1 and p[-1] > 0, "degree or leading coefficient")
    c = [0] * (m + 1)
    s = [0] * (m + 1)
    with v_file.open("rb") as f:
        for i in reversed(range(m)):
            j, x, y = map(int, next(f).split())
            check(i == j, "coefficient order")
            c[i] = x
            s[i] = y
        check(not f.read(), "extra data")
    return p, c, s


def failures(p, s):
    return [i for i in range(len(p)-1) if p[i+1]*s[i] <= p[i]*s[i+1]]


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(65536), b""):
            h.update(block)
    return h.hexdigest()


def audit(p_file, v_file, n):
    p, c, s = read(p_file, v_file, n)
    check(min(s[:-1]) > 0, "full readout sign")
    if n < 14:
        check(min(c[:-1]) > 0, "vacuum readout sign")
    else:
        check([i for i, v in enumerate(c[:-1]) if v <= 0] == list(range(4321, 4980))
              and max(c[4321:4980]) < 0, "changed vacuum coefficient signs")
    check(not failures(p, s), "nonpositive full comparison")
    bad = failures(p, c)
    # Compare the vacuum readout with the full sum. A failure here is
    # diagnostic only. It does not enter the ordered test.
    neg = [i for i in bad if p[i+1]*c[i] < p[i]*c[i+1]]
    loc = f"{neg[0]}..{neg[-1]}" if neg else "-"
    print(f"bits={n} strict={1<<n} vacuum_negative={len(neg)} first..last={loc}")
    print("input ", digest(p_file))
    print("column", digest(v_file), flush=True)
    if n == 14:
        check(bad == neg == list(range(4600, 8722)), "changed vacuum comparisons")
        print("vacuum_negative_coefficients=659 first..last=4321..4979", flush=True)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("polynomial", type=Path)
    args.add_argument("column", type=Path)
    args.add_argument("sizes", type=int, nargs="+")
    opt = args.parse_args()
    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "1")
    with tempfile.TemporaryDirectory() as work:
        p = Path(work) / "p"
        v = Path(work) / "v"
        for n in opt.sizes:
            check(1 <= n <= 14, "sizes are 1 to 14")
            with p.open("wb") as out:
                subprocess.run([str(opt.polynomial.resolve()), str(n)],
                               stdout=out, check=True, env=env)
            with p.open("rb") as inp, v.open("wb") as out:
                subprocess.run([str(opt.column.resolve()), str(n)],
                               stdin=inp, stdout=out, check=True, env=env)
            audit(p, v, n)


if __name__ == "__main__":
    main()
