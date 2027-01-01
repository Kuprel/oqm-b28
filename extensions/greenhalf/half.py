"""Exact inverse-moment checks using two columns at half the depth."""

import argparse
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "greenpower"))
from moments import X, check, fmpz_poly, pencil, rows, scalar, solve


def run(n):
    check(n >= 3, "too few sites")
    data, weights = rows(n)
    for level in [0, 1]:
        a = pencil(n, data, level)
        for i in range(len(data)):
            for j in range(i):
                check(weights[i]*a[i, j] == weights[j]*a[j, i], "weighted symmetry")
    p = scalar(n, data)
    w = [fmpz_poly([1]) for _ in data]
    for _ in range(n//2):
        w = solve(n, data, p, w)
    v = solve(n, data, p, w) if n % 2 else w
    r = sum(weights[i]*x*y for i, (x, y) in enumerate(zip(w, v)))
    del w, v
    q = p**n
    d = q.degree()
    check(r.degree() <= d and d == 2*n*len(data), "degrees")
    check(all(r[i] >= 0 for i in range(d+1)), "column total")
    check(all(r[i+1]*q[i] <= r[i]*q[i+1] for i in range(d)), "ratio")
    h = (2*(n+X)**2)**n * r - n**n*q
    check(h.degree() <= d, "upper degree")
    pos = [i for i in range(d+1) if h[i] > 0]
    neg = [i for i in range(d+1) if h[i] < 0]
    check(pos and (not neg or max(pos) < min(neg)), "threshold signs")
    print(f"N={n} classes={len(data)} degree={d} pos={max(pos)} neg={min(neg) if neg else '-'} PASS", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", nargs="+", type=int)
    for n in parser.parse_args().sizes:
        run(n)
