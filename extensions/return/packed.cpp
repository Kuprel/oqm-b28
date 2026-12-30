// Exact return coefficients using GMP limb arrays and widening digits.
// The final inner product uses twice the last digit width.
#include <gmp.h>
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Limb = mp_limb_t;
using Size = std::size_t;
static_assert(GMP_NAIL_BITS == 0);

static void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

// One digit per coefficient. At step j its unsigned value is at most
// (17N)^j. Reserve extra space for row sums and the final inner product.
static Size width(int j, int n) {
    int bits = 0;
    while ((1 << bits) < 17*(n+1)) ++bits;
    return (j*bits + n + bits + 4 + GMP_NUMB_BITS-1) / GMP_NUMB_BITS;
}

static void widen(Limb* x, Size count, Size from, Size to) {
    if (from == to) return;
    require(to > from, "narrowing");
    while (count--) {
        Limb* dest = x + count*to;
        Limb* src = x + count*from;
        if (dest != src) std::copy_backward(src, src+from, dest+from);
        std::fill(dest+from, dest+to, 0);
    }
}

static void expand(mpz_t z, const Limb* src, Size steps, Size digit,
                   std::vector<Limb>& tmp) {
    for (Size k = 0; k < steps; ++k)
        std::copy_n(src+k*digit, digit, tmp.data()+2*k*digit);
    mpz_import(z, tmp.size(), -1, sizeof(Limb), 0, 0, tmp.data());
}

static void verify(int n) {
    const auto start = std::chrono::steady_clock::now();
    const int N = n+1, m = n*n;
    const Size d = Size(1) << n;
    const Size cap = d * (m+1) * width(m,n);
    std::unique_ptr<Limb[]> x(new Limb[cap]), y(new Limb[cap]);
    std::vector<Size> flips;
    for (int j = 0; j < n; ++j) flips.push_back((Size(3) << j) & (d-1));
    Size digit = width(0,n);
    std::fill_n(x.get(), d*digit, 0);
    x[0] = 1;

    for (int step = 1; step <= m; ++step) {
        // Increase the digit width once every 16 steps.
        Size next = width(std::min(m, 16*((step+15)/16)), n);
        widen(x.get(), d*step, digit, next);
        digit = next;
        const Size len = digit * step;
        for (Size i = 0; i < d; ++i) {
            const int k = __builtin_popcountll(i);
            Limb* dest = y.get() + i*(len+digit);
            Limb* v = x.get() + i*len;
            require(!mpn_mul_1(dest, v, len, 9*N-4*k), "diagonal carry");
            std::fill_n(dest+len, digit, 0);
            require(!mpn_addmul_1(dest+digit, v, len, 6*N-4*k), "linear carry");
            for (int j = 0; j < n; ++j) {
                Limb* vj = x.get() + (i^flips[j])*len;
                require(!mpn_addmul_1(dest+digit, vj, len, 2), "flip carry");
                if (j && ((i >> (j-1)) & 1))
                    require(!mpn_addmul_1(dest, vj, len, 4), "pair carry");
            }
        }
        x.swap(y);
        if (step%32 == 0 || step==m) {
            auto dt = std::chrono::steady_clock::now()-start;
            std::cerr << "n=" << n << " step=" << step << "/" << m
                      << " time=" << std::chrono::duration<double>(dt).count() << "s\n";
        }
    }
    y.reset();

    const Size len = (m+1)*digit;
    const mp_bitcnt_t shift = 2*digit*GMP_NUMB_BITS;
    std::vector<Limb> tmp(2*len);
    mpz_t total, v, coeff, bound;
    mpz_inits(total, v, coeff, bound, nullptr);
    for (Size i = 0; i < d; ++i) {
        expand(v, x.get()+i*len, m+1, digit, tmp);
        mpz_addmul(total, v, v);
    }
    x.reset();

    mpz_ui_pow_ui(bound, 17*N, 2*m);
    mpz_mul_ui(bound, bound, d);
    require(mpz_sizeinbase(bound, 2) < shift, "radix");
    for (int k = 0; k <= 2*m; ++k) {
        mpz_fdiv_r_2exp(coeff, total, shift);
        require(mpz_sgn(coeff) > 0 && mpz_cmp(coeff,bound) <= 0, "coefficient");
        mpz_out_str(stdout, 16, coeff);
        std::cout << '\n';
        mpz_fdiv_q_2exp(total, total, shift);
    }
    require(mpz_sgn(total) == 0, "degree");
    mpz_clears(total, v, coeff, bound, nullptr);
}

int main(int argc, char** argv) {
    try {
        require(argc == 2, "usage: return n");
        int n = std::stoi(argv[1]);
        require(1 <= n && n <= 20 && sizeof(Size) >= 8, "size");
        verify(n);
        std::cout.flush();
        require(bool(std::cout), "output");
    } catch (const std::exception& e) {
        std::cerr << "check failed: " << e.what() << "\n";
        return EXIT_FAILURE;
    }
}
