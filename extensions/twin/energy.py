"""Independent rational check of the energy estimate with a skew end operator."""
from fractions import Fraction
from pathlib import Path
from exact import Matrix, diagonal, identity, read, require, symmetric, tensor
from words import BIT, Tests, at, cover, site_bond, site_words

HERE = Path(__file__).resolve().parent
UNIT = 2**44
X = Matrix([{1-x: 1} for x in range(2)], 2)
Z = diagonal([1, -1])


def energy(name, *, max_levels=64, folder=HERE):
    """The energy of a filled block. Returns the constants of the certificate."""
    c, test = read(folder / f"{name}.json.gz"), Tests(name)
    eps = Fraction(c["u"], 4 * c["q"])
    EMPTY = len(c["R"]) - 1
    words = site_words(c, 6, {EMPTY: 0})
    d, count = words.states, len(c["CL"])
    require(4 < count <= max_levels, "wrong number of energy levels")
    e, cr, ch, d0 = (Fraction(c[key], UNIT) for key in ("E", "c", "c_hard", "d0"))
    d1 = [Fraction(x, UNIT) for x in c["d"]]
    s = [symmetric(a, UNIT) for a in c["S"]]
    soft = []
    for a in c["Lambda"]:
        require(len(a) == 64 and all(len(row) == 64 for row in a), "skew matrix size")
        require(all(a[i][j] == -a[j][i] for i in range(64) for j in range(64)), "skew symmetry")
        soft.append(Matrix([{i: v for i, v in enumerate(row) if v} for row in a], 64, UNIT))
    sign = tensor(identity(32), Z)
    p = [[symmetric(a, UNIT, 2, d) for a in part] for part in c["P"]]
    r = [[symmetric(a, UNIT, d, 2) for a in part] for part in c["Q"]]
    left, right, hard = ([symmetric(a, UNIT) for a in c[key]] for key in ("CL", "CR", "X"))
    one, six, h = identity(2**7), identity(2**6), site_bond(7, 5, eps)

    # In front of the block and at the ends of the chain
    total = h + d0 * one + tensor(BIT, s[0]) - tensor(s[0], BIT)
    total -= words.after_bit(p[0][0]) + words.before_bit(r[0][0])
    test(total, "in front of the block")
    total = six + s[0] - words.whole(left[0])
    for k in range(5):
        total += site_bond(6, k, eps)
    test(total, "left end")
    test(cr * six - s[2] - words.whole(right[0]), "behind the block")
    total = ch * six + site_bond(6, 5, eps) + site_bond(6, 6, eps) - s[0]
    test(total - words.whole(hard[0]), "right end")

    # Inside the block, for both pieces and both of their knots
    slope, length = [Fraction(1), Fraction(1, 4), Fraction(0)], [600, 200]
    for piece in (0, 1):
        for q in (piece, piece + 1):
            shift = d0 if q == piece else d1[piece]
            total = (slope[q] + Fraction(1, 800)) * h + (shift - (1 + e) / 800) * one
            total += Fraction(1, 800) * tensor(sign @ soft[q] - soft[q] @ sign, X)
            total -= Fraction(1, 800) * tensor(soft[q].transpose() @ soft[q], BIT)
            total += tensor(BIT, s[q]) - tensor(s[q], BIT)
            total += Fraction(1, length[piece]) * tensor(s[piece + 1] - s[piece], BIT)
            total -= words.after_bit(p[q][0]) + words.before_bit(r[q][0])
            test(total, f"piece {piece}, knot {q}")

    # Longer words
    run = diagonal([int(i == 2 * EMPTY) for i in range(4 * d)])  # twelve empty sites
    for k in range(count):
        test(words.step(p[0][k], r[0][k], at(p[0], k + 1), at(r[0], k + 1)), f"level {k}")
        for piece in (0, 1):
            change = Fraction(1, length[piece]) * (p[piece + 1][k] - p[piece][k])
            for q in (piece, piece + 1):
                total = words.step(p[q][k] - change, r[q][k], at(p[q], k + 1), at(r[q], k + 1))
                if k == 4:
                    total += e / 800 * run
                test(total, f"level {k}, piece {piece}, knot {q}")
        test(words.close_left(left[k], r[0][k], at(left, k + 1)), f"left end, level {k}")
        test(words.close_right(right[k], p[2][k], at(right, k + 1)), f"behind, level {k}")
        test(words.close_right(hard[k], p[0][k], at(hard, k + 1)), f"right end, level {k}")
        test(left[k] + hard[k], f"short chain, level {k}")

    w = cr + (599 * d0 + 601 * d1[0] + 199 * d0 + 201 * d1[1]) / 2
    return test.number, {"eps": eps, "E": e, "d": d0, "w": w, "ch": ch}
