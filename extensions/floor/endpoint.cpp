// Run through check.sh to decode both inputs before verification.
#define main spin_interval_main
#include "check_block.cpp"
#undef main
#include <fstream>

// Check S*H by approximating S*H = G*G^T / T, where H already has
// the unit local margin subtracted. One real unit here is 1/(2*S*den)
// in the original certificate. The Gram entries use 80 bits plus sign.
namespace precise {
using U = unsigned __int128;
constexpr Z T = Z(1) << 50;
constexpr Z bound = Z(1) << 80;
constexpr Z error = Z(1) << 30;
struct Part {
    int64_t lo, hi;
    explicit Part(Z z) {
        require(-bound < z && z < bound, "factor entry out of range");
        lo = int64_t((z%T + T)%T);
        hi = int64_t((z - lo)/T);
    }
    Z value() const { return Z(hi)*T + lo; }
};
using Line = std::vector<Part>;

// Exact floor of the partial dot product divided by T. The low sum
// is nonnegative and < 2^113. The two other sums are computed modulo
// 2^128. For 8192 terms, |hi| <= 2^30 and 0 <= lo < 2^50 give
// |sum hi*hi| <= 2^73 and |sum (hi*lo + lo*hi)| < 2^94. The signed
// result thus has magnitude < 2^124 and its sign is unambiguous.
static Z floor_dot(const Line& a, const Line& b, int n) {
    U l = 0, m = 0, h = 0;
    for (int i = 0; i < n; ++i) {
        const Part x = a[i], y = b[i];
        l += U(x.lo)*y.lo;
        m += U(x.hi)*y.lo + U(x.lo)*y.hi;
        h += U(x.hi)*y.hi;
    }
    U w = (h << 50) + m + (l >> 50);
    if (w < (U(1) << 124)) return Z(w);
    require(U(0) - w < (U(1) << 124), "dot product out of range");
    return -Z(U(0) - w);
}

// Nearest integer to r*T/p. Divide in two stages so that the shifted
// remainders stay below 2^105. Ties go away from zero.
static Z nearest(Z r, Z p) {
    constexpr Z b = Z(1) << 25;
    Z x = mag(r), q = x/p, v = (x%p)*b;
    require(q < (Z(1) << 30), "unsafe quotient");
    q = q*b + v/p;
    v = (v%p)*b;
    q = q*b + (v + p/2)/p;
    return r < 0 ? -q : q;
}

// Largest g < bound satisfying g*g/T <= v. Evaluate the ceiling of
// g*g/T exactly using the high and low digits.
static Z pivot(Z v) {
    require(v > 0, "nonpositive pivot");
    Z lo = 0, hi = bound;
    while (hi-lo > 1) {
        Z g = (lo+hi)/2, a = g/T, b = g%T;
        Z square = a*a*T + 2*a*b + (b*b + T-1)/T;
        if (square <= v) lo = g;
        else hi = g;
    }
    require(lo > 0, "zero pivot");
    return lo;
}

static void verify_block(const Block& a) {
    int n = a.d;
    require(n == 8192, "unexpected order");
    Z peak = 0;
    for (int i = 0; i < n; ++i) peak = std::max(peak, a(i,i));
    require(peak > 0 && peak < (Z(1) << 109), "invalid diagonal scale");
    const Z scale = ((Z(1) << 109)-1)/peak;
    std::vector<Line> gram(n);
    for (int i = 0; i < n; ++i) {
        Line& x = gram[i];
        x.reserve(i+1);
        for (int j = 0; j < i; ++j) {
            Z value = a(i,j);
            require(mag(value) <= peak, "large off-diagonal entry");
            Z r = scale*value - floor_dot(x,gram[j],j);
            x.emplace_back(nearest(r,gram[j][j].value()));
            // The absolute residual is < 1 + 2^80/(2*T) < error.
        }
        Z v = a(i,i);
        require(v > 0, "nonpositive diagonal");
        x.emplace_back(pivot(scale*v-floor_dot(x,x,i)-n*error));
        // The diagonal residual is > n*error - 1. By symmetry all
        // off-diagonal residuals in this row sum to < (n-1)*error
        // in absolute value, so the residual is positive definite.
    }
    std::cout << "  " << a.t << "/" << a.den << "  scale " << decimal(scale)
              << "  row slack at least " << decimal(error-1) << std::endl;
}
} // namespace precise

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int m, den, lo, hi;
    require(bool(std::cin >> m >> den >> lo >> hi), "missing header");
    require(m == 13 && den == 100000 && lo == 46001 && hi == 46010, "invalid header");
    constexpr int d = 8192, h = d/2;
    Matrix a = witness(h), s = symmetric(h);
    Z bound = norm_bound(a) + norm_bound(s);
    require(bound > 0, "zero witness");
    std::cout << "Witness norm at most " << decimal(bound) << std::endl;
    Matrix left = symmetric(h), b = symmetric(h);
    std::cin >> std::ws;
    require(std::cin.eof() && !std::cin.bad(), "unexpected trailing data or read error");
    require(bound == Z(10883269733854358257ULL), "unexpected witness bound");
    // Signed, little-endian, 64-bit integer corrections in upper triangle order.
    // Decode explicitly, including the most negative possible input.
    require(argc == 2, "supply the uncompressed correction file");
    std::ifstream src(argv[1], std::ios::binary);
    require(bool(src), "cannot open correction");
    constexpr int k = 3, margin = 1;
    static_assert(k >= 1 && k <= 1000);
    for (int i = 0; i < h; ++i)
        for (int j = i; j < h; ++j) {
            unsigned char bytes[8];
            require(bool(src.read(reinterpret_cast<char*>(bytes), 8)), "short correction");
            Z added = 0;
            for (int u = 7; u >= 0; --u) added = 256*added + bytes[u];
            if (bytes[7] >= 128) added -= Z(1) << 64;
            Z v = b[i][j], t = 1*(v - left[i][j]);
            Z w = v + (t + (t >= 0 ? k/2 : -k/2))/k + added;
            require(mag(w) <= INT64_MAX, "correction outside int64");
            b[i][j] = b[j][i] = Entry(w);
        }
    require(src.peek() == EOF && src.eof() && !src.bad(), "trailing data or read error");
    precise::verify_block(Block{d,h,100000*k,46010*k+9,margin,a,s,b});
    std::cout << "Verified upper endpoint at local margin " << margin << std::endl;
    return 0;
} catch (const std::exception& e) {
    std::cerr << "Rejected: " << e.what() << "\n";
    return 1;
}
