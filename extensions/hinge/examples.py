"""Direct recurrences by mark degree for small cuts, independent of digit packing."""
from pathlib import Path

def row(n, k):
    m = 1 << n
    v = [[1]*m]
    for d in range(k):
        w = [[0]*m for j in range(d+2)]
        for j, z in enumerate(v):
            for x, c in enumerate(z):
                w[j][x] += c
                for i in range(n):
                    if (x >> i) & 1:
                        w[j][x ^ ((6 << i) % m)] += 4*c
                    else:
                        w[j][x] += 4*c
                        w[j+1][x] += 4*c
                    w[j+1][x ^ ((3 << i) % m)] += 2*c
        v = w
    p = [0]*(2*k+2)
    r = [0]*(2*k+2)
    for i, a in enumerate(v):
        for j, b in enumerate(v):
            p[i+j] += sum(a[x]*b[x] for x in range(m))
            r[i+j] += sum(a[x]*b[x^(3%m)] for x in range(m))
    assert p[0] == r[0] == m*(1+4*n)**(2*k)
    assert all(p[j] >= r[j] > 0 for j in range(2*k+1))
    assert all(r[j+2]*p[j] < r[j+1]*p[j+1] for j in range(2*k-1))
    q = next(i for i in range(1, 2*k+2) if r[i] < p[i-1])
    assert all(r[i] <= p[i-1] for i in range(q, 2*k+2))
    return n, k, q, 2*k-1, p[q-1] % 1000000007

def check(key, size, length):
    path = Path(__file__).resolve().parent / 'records' / (key+'.txt')
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    assert len(rows) == size
    for i, (n,k,q,num,residue) in enumerate(rows, 1):
        assert n == i and k == length(n) and 1 <= q <= 2*k+1
        assert num == 2*k-1 and 0 <= residue < 1000000007
        if n <= 7:
            assert row(n, k) == rows[n-1]
    print(key, len(rows), 'rows, direct comparisons through 7 bits')

if __name__ == '__main__':
    check('linear', 17, lambda n: 2*(n+1))
    check('square', 12, lambda n: 2*((n+1)**2//2))
