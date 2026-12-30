"""Check the 6-site cone with integer arithmetic and no external libraries."""
from hashlib import sha256
import json
from pathlib import Path

N = 5  # free bits
D = 1 << N
M = 793


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def charge(t, v):
    """Signed D(t), with the first bit of the recursion most significant."""
    out = []
    for x in range(D):
        sign, previous, acc = 1, 0, 0
        for j in range(N-1, -1, -1):
            acc += sign * (t + 2*previous) * v[x ^ (1 << j)]
            previous = (x >> j) & 1
            sign *= 1 - 2*previous
        out.append(acc + sign*(t - 1 + 2*previous)*v[x])
    return out


def shifted(t, v):
    d = 4*N + 1 + (4*N + 2)*t + (N+1)*t*t
    return [d*x-y for x, y in zip(v, charge(t, charge(t, v)))]


def natural(x):
    return type(x) is int and x >= 0


def combination(rays, claim, image):
    q, terms = claim
    require(natural(q) and q > 0, "denominator")
    total = [0]*D
    for a, j in terms:
        require(natural(a) and natural(j) and j < M, "term")
        for k, x in enumerate(rays[j]):
            total[k] += a*x
    require(total == [q*x for x in image], "failed combination")
    return len(terms)


def check(path):
    raw = path.read_bytes()
    rays, left, right = json.loads(raw)
    require(len(rays) == len(left) == len(right) == M, "row count")
    require(all(len(v) == D and all(type(x) is int for x in v) for v in rays),
            "integer coordinates")
    require(rays[0] == [1] + [0]*(D-1), "vacuum")
    count, zeros = 0, 0
    for v, l, r in zip(rays, left, right):
        a = shifted(0, v)
        b = [x-y for x, y in zip(shifted(1, v), a)]
        count += combination(rays, l, a) + combination(rays, r, b)
        g = [x-2*y-2*z for x, y, z in zip(charge(1, v), charge(0, v), v)]
        for u in rays:
            value = sum(x*y for x, y in zip(u, g))
            require(value >= 0, "negative pairing")
            zeros += int(value == 0)
    print(f"n={N} sites={N+1} dimension={D} generators={M} vacuum=0")
    print(f"representations={2*M} terms={count} nonnegative={M*M} zeros={zeros}")
    print("sha256=" + sha256(raw).hexdigest())


if __name__ == "__main__":
    check(Path(__file__).with_name("six.json"))
