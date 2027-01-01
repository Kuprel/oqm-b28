"""Exact polynomial checks with one pass over coefficients. Needs python-flint."""
import argparse
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "greenpower"))
from moments import X, check, fmpz, fmpz_poly, rows, scalar


def encode(n, k, data, weights, q):
    yield f"{n} {k} {len(data)} {q.degree()}"
    for i, (occ, flips) in enumerate(data):
        yield f"{weights[i]} {occ} {len(flips)}"
        for (j, bit), count in flips:
            yield f"{j} {bit} {count}"
    for i in range(q.degree(), -1, -1):
        yield q[i].str(16)


def compute(program, n, k, data, weights, q):
    p = subprocess.run([program], input="\n".join(encode(n, k, data, weights, q)),
                       text=True, stdout=subprocess.PIPE, check=True)
    coef = [fmpz(int(s, 16)) for s in p.stdout.splitlines()]
    check(len(coef) == q.degree()-2*k+1, "wrong column degree")
    return fmpz_poly(coef[::-1])


def run(program, n, short):
    check(n >= 3, "too few sites")
    divider = 1
    if short:
        while (divider+1)*2**(divider+1) <= n:
            divider += 1
    k = (n+divider-1)//divider
    data, weights = rows(n)
    p = scalar(n, data)
    q = p**k
    r = compute(program, n, k, data, weights, q)
    d = q.degree()
    check(d == 2*k*len(data) and r.degree() == d-2*k, "degrees")
    check(all(r[i] >= 0 for i in range(d+1)), "column total")
    check(all(r[i+1]*q[i] <= r[i]*q[i+1] for i in range(d)), "ratio")
    h = (2*(n+X)**2)**k * r - n**k*q
    check(h.degree() <= d, "upper degree")
    pos = [i for i in range(d+1) if h[i] > 0]
    neg = [i for i in range(d+1) if h[i] < 0]
    check(pos and (not neg or max(pos) < min(neg)), "threshold signs")
    print(f"N={n} k={k} classes={len(data)} degree={d} pos={max(pos)} "
          f"neg={min(neg) if neg else '-'} PASS", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", required=True, type=Path)
    parser.add_argument("--short", action="store_true")
    parser.add_argument("sizes", nargs="+", type=int)
    args = parser.parse_args()
    for n in args.sizes:
        run(args.program.resolve(), n, args.short)
