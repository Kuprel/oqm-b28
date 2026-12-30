// Enclose a positive zero of each return polynomial by directed rounding.
// With the coefficient split verified separately, each such zero is unique.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
constexpr U denominator = 65536;
constexpr U scale = U(1) << 55;

static void require(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}

// Bound (T / mass)^(n*n) applied to the vacuum after scaling by 2^55.
// All coefficients are nonnegative. u/denominator lies in [0,8].
static Wide norm(int n, U u, bool upper) {
    const U N = n+1, d = U(1) << n, q = denominator;
    const U mass = N*(3*q+u)*(3*q+u);
    std::vector<U> x(d), y(d);
    x[0] = scale;
    // The row sum is <= 81*N*q^2 and input entries are < 2^60.
    // Thus all accumulated products fit into 128 bits for n <= 20.
    for (int step = 0; step < n*n; ++step) {
        for (U i = 0; i < d; ++i) {
            const U h = __builtin_popcountll(i);
            Wide z = Wide(x[i])*((9*N-4*h)*q*q+(6*N-4*h)*q*u);
            for (int j = 0; j < n; ++j) {
                const U mask = (U(3) << j) & (d-1);
                const U prev = j ? (i >> (j-1)) & 1 : 0;
                z += Wide(x[i ^ mask])*(2*u*q+4*prev*q*q);
            }
            z = (z + (upper ? mass-1 : 0))/mass;
            require(z < (Wide(1) << 60), "intermediate bound");
            y[i] = U(z);
        }
        x.swap(y);
    }
    Wide total = 0;
    for (U v : x) {
        Wide a = Wide(v)*v;
        require(total <= ~Wide(0)-a, "norm overflow");
        total += a;
    }
    return total;
}

static bool negative(int n, U u) {
    const U goal = scale >> n;
    const Wide threshold = Wide(goal)*goal;
    if (norm(n, u, false) > threshold) return true;
    require(norm(n, u, true) < threshold, "indeterminate sign");
    return false;
}

int main(int argc, char** argv) {
    try {
        require(argc == 2, "usage: brackets last");
        const int last = std::stoi(argv[1]);
        require(1 <= last && last <= 20, "range");
        U previous = 8*denominator;
        for (int n = 1; n <= last; ++n) {
            U l = 0, h = previous;
            require(negative(n,l) && !negative(n,h), "initial signs");
            while (l+1 < h) {
                const U mid = (l+h)/2;
                if (negative(n,mid)) l = mid;
                else h = mid;
            }
            require(0 < l && h < previous, "strict separation");
            std::cout << "n=" << n << " low=" << l << " high=" << h
                      << " denominator=" << denominator << std::endl;
            previous = l;
        }
    } catch (const std::exception& e) {
        std::cerr << "check failed: " << e.what() << "\n";
        return 1;
    }
}
