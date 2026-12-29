"""Check the noise certificate with the full reward on the two preceding spins."""
from fractions import Fraction
from pathlib import Path
from words import site_changes
from exact import Matrix, diagonal, identity, read, require, symmetric, tensor
from words import BIT, Tests, at, cover, site_bond, site_words

HERE = Path(__file__).resolve().parent
UNIT = 2**44
EMPTY, FILLED = 12, 13
STATES = (EMPTY, FILLED, 17, 16)
X = Matrix([{1-x: 1} for x in range(2)], 2)
Z = diagonal([1, -1])


def operator(rows):
    require(len(rows) == 32 and all(len(r) == 32 for r in rows), "incorrect operator size")
    return Matrix([{i: a for i, a in enumerate(row) if a} for row in rows], 32, UNIT)


def reward(eps, d):
    """Expand the end correction and let the last bit act as a spectator."""
    # Row and column order 00, 10, 01, 11. The low bit is the earlier one.
    v = Matrix([{0: -273, 3: -4210}, {1: -273, 2: -10},
                {1: -4210, 2: -1823}, {0: -10, 3: -1823}], 4, 4096)
    swap = tensor(X, BIT)
    require(swap @ v @ swap == v.transpose(), "twist identity")
    g = 1 + eps
    op = tensor(BIT, g * identity(4) + v)
    sign = tensor(Z, BIT, BIT)
    total = sign @ op + op.transpose() @ sign - op.transpose() @ op
    total += site_bond(3, 1, eps)
    val = []
    for x in range(8):
        a, b = (x >> 1) & 1, (x >> 2) & 1
        val.append((eps+2*a)**2 + 4*g*b - eps**2 - 1)
    den = eps.denominator**2
    total += Fraction(1, den) * diagonal([int(n*den) for n in val])
    # Only four tensor states, each proved to recognize a singleton, occur.
    m = tensor(BIT, Matrix([{i: 1} for i in STATES], d))
    return tensor(m.transpose() @ total @ m, BIT)


def noise(name, *, max_levels=79, folder=HERE):
    """The cost of a localization. Returns the constants of the certificate."""
    c, test = read(folder / f"{name}.json.gz"), Tests(name)
    eps = Fraction(c["u"], c["D"])
    words = site_words(c, 5, {state: i for i, state in enumerate(STATES)})
    d, count = words.states, len(c["P"])
    require(9 < count <= max_levels, "wrong number of noise levels")
    scale, nu, gain, c1, c2 = (Fraction(c[key], UNIT) for key in ("C", "nu", "dnu", "c1", "c2"))
    require(min(scale, nu, gain) > 0, "wrong sign")
    s, sl, sr = (symmetric(c[key], UNIT) for key in ("S", "SL", "SR"))
    p = [symmetric(a, UNIT, 2, d) for a in c["P"]]
    r = [symmetric(a, UNIT, d, 2) for a in c["Q"]]
    left, right = ([symmetric(a, UNIT) for a in c[key]] for key in ("CL", "CR"))

    # The shortest words and the two ends
    total = scale * site_bond(6, 3, eps) + nu * identity(64) + tensor(BIT, s) - tensor(s, BIT)
    test(total - words.after_bit(p[0]) - words.before_bit(r[0]), "shortest words")
    total = scale * (site_bond(5, 1, eps) + site_bond(5, 2, eps)) + s + tensor(sl, BIT)
    test(total + nu * identity(32) - words.whole(left[0]), "left end")
    total = scale * site_bond(5, 3, eps) - tensor(BIT, sr) - s
    test(total - words.whole(right[0]), "right end")

    # The first bit precedes the five-bit operator. Its two linear
    # terms are transposes, so this tests the symmetric part directly.
    a = operator(c["La"])
    flip = tensor(X, identity(16))
    require(flip @ a @ flip == a.transpose(), "left flip identity")
    total = scale * (site_bond(6, 1, eps) + site_bond(6, 2, eps)) + c1 * identity(64)
    total += tensor(Z, a + a.transpose()) - 1/scale * tensor(BIT, a.transpose() @ a)
    test(total - tensor(identity(4), sl), "left end square")

    # The right matrix includes the last site of the prefix. Its
    # commutator with the last sign is coupled to the next flip.
    b = operator(c["Lb"])
    require(b.transpose() == -1 * b, "right skew symmetry")
    sign = tensor(identity(16), Z)
    total = (c2 - scale) * identity(256) + tensor(sr, identity(16))
    for k in range(3, 7):
        total += scale * site_bond(8, k, eps)
    total += tensor(identity(4), sign @ b - b @ sign, X)
    total -= 1/scale * tensor(identity(4), b.transpose() @ b, BIT)
    test(total, "right end square")

    # Longer words. At level 8 the words have 15 bits and hold a run on the bits 2, ..., 13.
    flips = symmetric(c["N"], c["D"], 2, d, 2)
    cover(words, flips, 15, site_changes(12, eps))
    runs = diagonal([int(i // 2 % d in (EMPTY, FILLED)) for i in range(4 * d)])
    for k in range(count):
        total = words.step(p[k], r[k], at(p, k + 1), at(r, k + 1))
        if k == 8:
            total += gain * runs - flips
        if k == 9:
            total += reward(eps, d)
        test(total, f"level {k}")
        test(words.close_left(left[k], r[k], at(left, k + 1)), f"left end, level {k}")
        test(words.close_right(right[k], p[k], at(right, k + 1)), f"right end, level {k}")
    return test.number, {"eps": eps, "C": scale, "nu": nu, "delta": gain, "c": 11 * nu + gain + c1 + c2}
