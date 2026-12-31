"""Check the small rational calculations for the point 100000/212943.

The inputs here include the residual, product and matrix estimates. The
Lean proof establishes those inputs as well as the convergence argument.
Run check.py for the full proof.
"""
from fractions import Fraction as F


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def parameters():
    u = F(100000, 212943)
    t = 1/u - 2
    require(t == F(12943, 100000) and F(".08") < t < F(".13"), "coupling change")
    require(F(".460135") < u < F(".46961") < F(".47"), "endpoint order")
    require(F(".47") - u == F(8321, 21294300), "margin below 0.47")
    require(F(".46961") - u == F(16223, 21294300000), "margin below 0.46961")
    require(u < F(50000, 106383), "comparison with the submitted point")
    print("Coupling", u, "    parameter", t, "    margin below 0.47", F(".47")-u)
    # RingConsequences uses the estimate from CutShort. Compare with the
    # sharper general estimate from the neighborhood proof.
    # 1.73205 < sqrt(3) < 2, so the squared error is at most the one below.
    b = F("1.73205")
    require(b*b < 3 < 2**2 and 0 < 2*(1-2*u) < u, "square root comparison")
    require((3*u*u + (u-b*(1-2*u))**2)/2 < F(".397169"), "two-bit bound")
    require(F(".397169")/503 < F(".00079"), "two-bit bound at 503 sites")
    require(3*u*u/2 < F(".3308"), "ring bound")
    require(F(".3308")/503 < F(".000658"), "ring bound at 503 sites")
    print("Ring ceiling from the boundary interpolation", 3*u*u/2)


def coercivity(M, N):
    # InsetBudget43 and InsetSquare. Both overlap bounds are zero.
    for bound, m, P, eta, gamma, left, right in (
            (M, ".428", "1.532", ".000302", ".00432", ".000110", ".000116"),
            (N, ".439375", "1.494", ".000425", ".00565", ".000164", ".000170")):
        m, P, eta, gamma, left, right = map(F, (m, P, eta, gamma, left, right))
        require(0 < m <= P and min(eta, gamma, bound, left, right) > 0, "row signs")
        slack = 4*eta*gamma*m/P - (F(1, bound)+left+right)**2
        require(slack > 0, "strict inverse inequality")
        print("Inverse bound", bound, "    squared inequality slack", slack)


def iteration(M, N):
    B, R = F("2.415"), F("4.562e-9")
    a, b, discount = F("1.01175"), F("1.0125"), F(".867")
    require(0 < N <= F(3, 4)*M and 1 <= M and 1 <= B, "inverse interpolation")
    require((b-a)*F(2, 3) == F(".0005"), "radius difference")
    require(discount**2*(b-a)*F(8, 9) > F(".0005"), "discount")
    require(F("1.733")**2 > 3 and b*b < 32**2*F(".0005")*2*a, "radius loss")
    require(F("1.733")*F(".613") <= F("1.063"), "quadratic factor")
    x = list(map(F, [".268", ".1376", ".0698", ".033", ".0106", ".0013"]))
    initial = 32*M*N*B*R
    require(initial == F(".2675441760768") < x[0], "strict initial step")
    print("Initial correction", initial, "    slack", x[0]-initial)
    total = F(0)
    for j, (current, nxt) in enumerate(zip(x, x[1:])):
        f = (F(11, 12), F(35, 36), 1, 1, 1)[j]
        require(1 - (1-F(N, M))*F(1, 3)**(j+1) <= f <= 1, "interpolation factor")
        loss = 2*(current + discount*total)
        require(1-loss > F(".06"), "positive denominator")
        require(f*F("1.063")*current**2 <= (1-f*loss)*nxt, "next correction")
        total += current
    # From the sixth step on, an envelope decreasing by halves suffices.
    require(total + 2*x[5] < F(".522"), "sum")
    require(1-2*(x[5] + discount*F(".522")) > F(".06"), "tail denominator")
    require(F("1.063")*x[5] < F(".06")/2, "tail contraction")
    print("Correction envelope sums to", total + 2*x[5])


if __name__ == "__main__":
    parameters()
    coercivity(1020, 744)
    iteration(1020, 744)
