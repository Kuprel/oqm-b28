// Exact walk counts and endpoint ratios for the periodic chain.
// Compile as C++17 and link GMP. No floating-point arithmetic is used.
#include <gmpxx.h>
#include <utility>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Integer = mpz_class;
using Layer = std::vector<Integer>;

void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

struct Row {
    unsigned weight = 0;
    unsigned idle = 0;
    std::vector<unsigned> occupied;
    std::vector<unsigned> empty;
};

std::vector<Row> transitions(unsigned n) {
    const unsigned end = 1U << n;
    const unsigned none = std::numeric_limits<unsigned>::max();
    std::vector<unsigned> orbit(end, none), rep;
    std::vector<Row> rows;
    for (unsigned x = 1; x < end; ++x) {
        if (orbit[x] != none || !__builtin_parity(x)) continue;
        const unsigned r = rep.size();
        rep.push_back(x);
        rows.emplace_back();
        unsigned y = x;
        do {
            check(orbit[y] == none, "rotation orbit");
            orbit[y] = r;
            ++rows.back().weight;
            y = (y >> 1) | ((y & 1U) << (n-1));
        } while (y != x);
        check(n % rows.back().weight == 0, "period");
    }
    unsigned mass = 0;
    for (std::size_t r = 0; r < rep.size(); ++r) {
        unsigned x = rep[r];
        auto& row = rows[r];
        mass += row.weight;
        for (unsigned i = 0; i < n; ++i) {
            unsigned y = x ^ (1U << ((i+1) % n)) ^ (1U << ((i+2) % n));
            check(orbit[y] != none, "transition");
            if ((x >> i) & 1U) row.occupied.push_back(orbit[y]);
            else row.empty.push_back(orbit[y]);
        }
        row.idle = row.empty.size();
    }
    check(mass == end/2, "state count");
    return rows;
}

// Evaluate all polynomials at X = 2^bits. An occupied site has
// the same destination for both choices, so add that subtotal once.
void advance(const std::vector<Row>& rows, const Layer& a, Layer& b, unsigned bits) {
    Integer jump;
    for (std::size_t i = 0; i < rows.size(); ++i) {
        const auto& row = rows[i];
        Integer& stay = b[i];
        stay = 0;
        for (auto j : row.occupied) stay += a[j];
        if (row.idle) {
            mpz_addmul_ui(stay.get_mpz_t(), a[i].get_mpz_t(), row.idle);
            jump = stay + a[i]*row.idle;
        } else jump = stay;
        for (auto j : row.empty) jump += a[j];
        mpz_mul_2exp(jump.get_mpz_t(), jump.get_mpz_t(), bits);
        stay += jump;
    }
}

// For lengths u and v, summing the pointwise product gives the free
// path polynomial of length u+v by time reversal. Rotation multiplicities
// are needed because the sum runs over configurations.
Layer product(const std::vector<Row>& rows, const Layer& a, const Layer& b,
              unsigned k, unsigned bits, unsigned n) {
    Integer sum = 0, term;
    for (std::size_t i = 0; i < rows.size(); ++i) {
        term = a[i]*b[i];
        mpz_addmul_ui(sum.get_mpz_t(), term.get_mpz_t(), rows[i].weight);
    }
    Layer p(k+1);
    for (Integer& v : p) {
        mpz_fdiv_r_2exp(v.get_mpz_t(), sum.get_mpz_t(), bits);
        check(v > 0, "free coefficient");
        sum >>= bits;
    }
    Integer base;
    mpz_ui_pow_ui(base.get_mpz_t(), n, k);
    base <<= n-1;
    check(sum == 0 && p[0] == base && p[1] == 2*k*base, "free polynomial");
    return p;
}

unsigned compare(const Layer& p, const Layer& next, unsigned n, bool chart = false) {
    const unsigned k = p.size()-1;
    check(next.size() == k+2, "lengths");
    const unsigned long m = 1UL << (n-1);
    Integer prev = 0;
    for (unsigned j = 0; j <= k; ++j) {
        Integer d = p[j];
        if (j+1 <= k) d += 2*p[j+1];
        if (j+2 <= k) d += p[j+2];
        d *= n;
        if (j+2 <= k+1) d -= next[j+2];
        check(d >= 0 && mpz_divisible_ui_p(d.get_mpz_t(),m), "singleton coefficient");
        d /= m;
        if (chart) std::cout << n << ' ' << k << ' ' << j << ' ' << p[j] << ' ' << d << '\n';
        if (j && d*p[j-1] <= prev*p[j]) {
            std::cerr << "N=" << n << " k=" << k << " j=" << j << '\n';
            throw std::runtime_error("strict comparison");
        }
        prev = std::move(d);
    }
    check(prev*m == n*p[k], "top degree");
    return k;
}

void print_table(unsigned n, const Layer& p) {
    std::cout << n;
    for (const auto& c : p) std::cout << ' ' << c;
    std::cout << std::endl;
}

// Check every length in order without matrix products at half length.
// One packed vector per orbit suffices for each of the two working layers.
void all_lengths(unsigned n, const std::vector<Row>& rows, unsigned bits, bool ratios) {
    const unsigned depth = n*n;
    Layer a(rows.size(),1), b(rows.size()), p(depth+1);
    unsigned strict = 0, endpoints = 0;
    Layer previous(1, 1UL << (n-1));
    Integer base = 1UL << (n-1);
    for (unsigned k = 1; k <= depth; ++k) {
        advance(rows,a,b,bits);
        a.swap(b);
        Integer total = 0;
        for (std::size_t i = 0; i < rows.size(); ++i)
            mpz_addmul_ui(total.get_mpz_t(), a[i].get_mpz_t(), rows[i].weight);
        for (unsigned j = 0; j <= k; ++j) {
            mpz_fdiv_r_2exp(p[j].get_mpz_t(), total.get_mpz_t(), bits);
            check(p[j] > 0, "free coefficient");
            total >>= bits;
        }
        base *= n;
        check(total == 0 && p[0] == base && p[1] == 2*k*base, "base coefficients");
        if (ratios) {
            Layer row(p.begin(),p.begin()+k+1);
            endpoints += compare(previous,row,n);
            previous.swap(row);
        }
        for (unsigned j = 1; j < k; ++j) {
            check((j+1)*p[j+1] < (2*k-j)*p[j], "adjacent comparison");
            ++strict;
        }
    }
    // One further free row is needed for the endpoint fractions at depth.
    if (ratios) {
        advance(rows,a,b,bits);
        Integer total = 0;
        for (std::size_t i = 0; i < rows.size(); ++i)
            mpz_addmul_ui(total.get_mpz_t(), b[i].get_mpz_t(), rows[i].weight);
        Layer last(depth+2);
        for (auto& x : last) {
            mpz_fdiv_r_2exp(x.get_mpz_t(), total.get_mpz_t(), bits);
            total >>= bits;
        }
        check(total == 0 && last[0] == n*base && last[1] == 2*(depth+1)*last[0], "extra row");
        endpoints += compare(previous,last,n);
        check(endpoints*2 == depth*(depth+1), "fraction count");
        std::cerr << "N=" << n << " lengths=" << depth << " ratios=" << endpoints
                  << " last_mod_1000000007=" << last.back() % 1000000007UL << std::endl;
    }
    Integer right;
    mpz_ui_pow_ui(right.get_mpz_t(), n, depth);
    unsigned split = 0;
    bool negative = false;
    for (unsigned j = 0; j <= depth; ++j) {
        Integer left = p[j] << (3*n);
        if (left < right) negative = true;
        if (left > right) {
            check(!negative, "second sign change");
            split = j;
        }
        right *= 2*depth-j;
        check(mpz_divisible_ui_p(right.get_mpz_t(),j+1), "binomial");
        right /= j+1;
    }
    check(2*strict == depth*(depth-1), "comparison count");
    std::cout << "N=" << n << " orbits=" << rows.size() << " lengths=" << depth
              << " equal=" << depth << " strict=" << strict
              << " split=" << split << " last_mod_1000000007=" << p[depth] % 1000000007UL
              << std::endl;
}

void run(unsigned n, const std::string& mode) {
    const bool table = mode == "--both" || mode == "--counts";
    check(n >= 3 && n <= 21, "supported range");
    const auto rows = transitions(n);
    const unsigned length = n*n + (n % 2);
    // There are at most 4n choices per step even if every mark is allowed.
    // This upper bound on the total count prevents carries between coefficients.
    Integer bound;
    mpz_ui_pow_ui(bound.get_mpz_t(), 4*n, length+2);
    bound <<= n-1;
    const unsigned bits = mpz_sizeinbase(bound.get_mpz_t(), 2);
    if (mode == "--all" || mode == "--joint")
        return all_lengths(n,rows,bits,mode == "--joint");
    Layer a(rows.size(),1), b(rows.size());
    for (unsigned k = 0; k < length/2; ++k) {
        advance(rows,a,b,bits);
        a.swap(b);
    }
    if (table && n % 2) print_table(n,product(rows,b,a,length-1,bits,n));
    if (mode == "--counts" && n % 2) return;
    auto p = product(rows,a,a,length,bits,n);
    if (table && !(n % 2)) print_table(n,p);
    if (mode == "--counts") return;
    advance(rows,a,b,bits);
    auto p1 = product(rows,a,b,length+1,bits,n);
    auto p2 = product(rows,b,b,length+2,bits,n);
    const unsigned first = compare(p,p1,n,mode == "--chart");
    const unsigned second = compare(p1,p2,n);
    auto& log = (table || mode == "--chart") ? std::cerr : std::cout;
    log << "N=" << n << " orbits=" << rows.size() << " even=" << length
        << " strict=" << first+second << " bits=" << bits
        << " last_mod_1000000007=" << p2.back() % 1000000007UL
        << std::endl;
}
}

int main(int argc, char** argv) try {
    check(argc > 2, "usage: packed MODE SIZE [SIZE ...]");
    const std::string mode = argv[1];
    check(mode == "--counts" || mode == "--endpoints" || mode == "--all" || mode == "--both" ||
          mode == "--joint" || mode == "--chart",
          "choose --counts, --endpoints, --all, --both, --joint, or --chart");
    for (int i = 2; i < argc; ++i) {
        std::size_t pos = 0;
        const auto n = std::stoul(argv[i], &pos);
        check(pos == std::string(argv[i]).size() && 3 <= n && n <= 21, "supported range");
        run(static_cast<unsigned>(n),mode);
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
