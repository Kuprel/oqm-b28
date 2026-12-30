"""Check the final scalar inequalities with standard-library rational arithmetic.

These checks take the analytic and matrix estimates as inputs. The Lean
theorems verify those estimates. See also ../strict for a second calculation.
"""
from fractions import Fraction as F


def require(test):
    if not test:
        raise ArithmeticError("Scalar check failed")


def main():
    u = F(50000, 106383)
    eps = 1/u - 2
    require(eps == F(12766, 100000))
    require(F("0.47") - u == F(1, 10638300))
    require(F("0.460135") < u)
    require(2 * u**2 < F("0.665")**2)
    print("u =", u, "    0.47 - u =", F("0.47")-u, "    epsilon =", eps)

    # InsetStrictBudget and InsetSquare, with d = 0.
    eta, gamma, change = F(".00068"), F(".009"), 2*F(".000205")
    M, N = 880, 660
    for m, p, bound in [(F(".428"), F("1.532"), M), (F(".439375"), F("1.494"), N)]:
        require(0 < m <= p and eta > 0 and gamma > 0 and bound > 0)
        slack = 4*eta*gamma*m/p - (F(1, bound) + change)**2
        require(slack > 0)
        print("Inverse bound", bound, "   squared inequality slack", slack)

    # InsetWindow, InsetThirdsRadii and InsetWindowSteps.
    B, residual = F("2.415"), F("5.94e-9")
    a, b, discount = F("1.01175"), F("1.0125"), F(".867")
    require(F("5.938e-9") < residual and 0 < N <= F(3, 4)*M)
    require((b-a)*F(2, 3) == F(".0005"))
    require(discount**2*(b-a)*F(8, 9) > F(".0005"))
    require(F("1.733")**2 > 3 and b*b < 32**2*F(".0005")*2*a)
    require(F("1.733")*F(".613") <= F("1.063"))
    x = list(map(F, [".268", ".1376", ".0698", ".033", ".0106", ".0013"]))
    initial = 32*M*N*B*residual
    require(initial == F(".26661229056") < x[0])
    print("Initial correction", initial, "<", x[0])

    total = F(0)
    for j, (v, nxt) in enumerate(zip(x, x[1:])):
        f = [F(11, 12), F(35, 36), 1, 1, 1][j]
        require(1 - (1-F(N, M)) * F(1, 3)**(j+1) <= f <= 1)
        loss = 2*(v + discount*total)
        require(1-loss > F(".06"))
        require(f*F("1.063")*v*v <= (1-f*loss)*nxt)
        total += v

    # For every j >= 5, x_j <= x_5 and the entire tail sums to 2*x_5.
    require(total + 2*x[5] < F(".522"))
    require(1-2*(x[5] + discount*F(".522")) > F(".06"))
    require(F("1.063")*x[5] < F(".06")/2)
    print("Verified all scalar transitions and geometric tail. Sum =", total + 2*x[5])


if __name__ == "__main__":
    main()

