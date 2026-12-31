// Integer marked-path comparisons for periodic B28. C++17 and GMP.
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = mpz_class;
using Layer = std::vector<Integer>;

static void check(bool test, const char* what) {
    if (!test) throw std::runtime_error(what);
}

struct Row {
    unsigned size = 0, idle = 0;
    std::vector<unsigned> ordinary, marked;
};

static std::vector<Row> quotient(unsigned n) {
    const unsigned limit = 1U << n;
    const unsigned missing = std::numeric_limits<unsigned>::max();
    std::vector<unsigned> index(limit, missing), word;
    std::vector<Row> rows;
    for (unsigned x = 0; x < limit; ++x) {
        if (index[x] != missing || !__builtin_parity(x)) continue;
        const unsigned r = word.size();
        word.push_back(x);
        rows.emplace_back();
        unsigned y = x;
        do {
            check(index[y] == missing, "orbit overlap");
            index[y] = r;
            ++rows.back().size;
            y = (y * 2) % limit + (y >> (n - 1));
        } while (y != x);
        check(n % rows.back().size == 0, "orbit length");
    }
    unsigned total = 0;
    for (unsigned i = 0; i < word.size(); ++i) {
        unsigned x = word[i];
        Row& row = rows[i];
        total += row.size;
        for (unsigned j = 0; j < n; ++j) {
            unsigned y = x ^ (1U << ((j + 1) % n)) ^ (1U << ((j + 2) % n));
            check(index[y] != missing, "destination");
            // A set bit denotes an occupation, bit zero in the Lean basis.
            if ((x >> j) & 1U) row.ordinary.push_back(index[y]);
            else ++row.idle;
            row.marked.push_back(index[y]);
        }
    }
    check(total == limit / 2, "configuration count");
    return rows;
}

static void run(unsigned n, unsigned depth, bool emit) {
    check(3 <= n && n <= 21 && depth >= 1 && depth <= 1024, "range");
    const auto rows = quotient(n);
    const std::size_t m = rows.size(), stride = depth + 1;
    Layer a(m*stride), b(m*stride), sums(stride);
    for (std::size_t i = 0; i < m; ++i) a[i*stride] = 1;
    unsigned long strict = 0;
    Integer expected = 1U << (n-1);
    for (unsigned k = 1; k <= depth; ++k) {
        std::fill_n(sums.begin(), k+1, 0);
        for (std::size_t i = 0; i < m; ++i) {
            const auto& row = rows[i];
            auto out = b.data() + stride*i;
            auto src = a.data() + stride*i;
            out[0] = src[0]*row.idle;
            for (unsigned j = 1; j < k; ++j)
                out[j] = (src[j]+2*src[j-1])*row.idle;
            out[k] = src[k-1]*(2*row.idle);
            for (unsigned h : row.ordinary) {
                auto dest = a.data() + stride*h;
                for (unsigned j = 0; j < k; ++j) out[j] += dest[j];
            }
            for (unsigned h : row.marked) {
                auto dest = a.data() + stride*h;
                for (unsigned j = 0; j < k; ++j) out[j+1] += dest[j];
            }
            for (unsigned j = 0; j <= k; ++j) {
                check(out[j] > 0, "path count");
                sums[j] += out[j]*row.size;
            }
        }
        expected *= n;
        check(sums[0] == expected, "ordinary paths");
        check(sums[1] == 2*k*sums[0], "first coefficient");
        if (!emit) for (unsigned j = 1; j < k; ++j) {
            if ((j+1)*sums[j+1] >= (2*k-j)*sums[j]) {
                std::cerr << "Failed at " << n << ' ' << k << ' ' << j << '\n';
                throw std::runtime_error("strict inequality");
            }
            ++strict;
        }
        a.swap(b);
    }
    if (emit) {
        std::cout << n;
        for (const Integer& x : sums) std::cout << ' ' << x;
        std::cout << std::endl;
        return;
    }
    // For the terminal length, check the weaker change-of-sign test directly.
    // The two sides are the natural numbers called 'above' and 'reference' in Lean.
    Integer right;
    mpz_ui_pow_ui(right.get_mpz_t(), n, depth);
    unsigned split = 0;
    bool negative = false;
    for (unsigned j = 0; j <= depth; ++j) {
        Integer left = sums[j] << (3*n);
        if (left < right) negative = true;
        if (left > right) {
            check(!negative, "second change of sign");
            split = j;
        }
        right *= 2*depth-j;
        check(mpz_divisible_ui_p(right.get_mpz_t(),j+1), "binomial");
        right /= j+1;
    }
    check(2*strict == depth*(depth-1), "comparison count");
    std::cout << "N=" << n << " orbits=" << m << " lengths=" << depth
              << " equal=" << depth << " strict=" << strict
              << " split=" << split << " last_mod_1000000007=" << sums[depth] % 1000000007UL << std::endl;
}

int main(int argc, char** argv) try {
    check(argc > 1, "supply one or more ring sizes");
    const bool emit = std::string(argv[1]) == "--counts";
    check(!emit || argc > 2, "missing size after --counts");
    for (int j = emit ? 2 : 1; j < argc; ++j) {
        unsigned n = std::stoul(argv[j]);
        run(n, n*n, emit);
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
