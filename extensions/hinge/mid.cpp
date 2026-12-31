// A path with a prescribed move at its midpoint, evaluated at a large power of two.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Z = mpz_class;

static void require(bool test) {
    if (!test) throw std::runtime_error("bad input or coefficient test");
}

static void run(unsigned n, unsigned k) {
    require(1 <= n && n <= 20 && k > 0 && k <= 2000);
    const unsigned m = 1U << n;
    const unsigned bits = n+1 + (2*k)*mpz_sizeinbase(Z(1+10*n).get_mpz_t(),2);
    std::vector<Z> v(m,1), w(m);
    Z a,b;
    for (unsigned d = 0; d < k; ++d) {
        for (unsigned x = 0; x < m; ++x) {
            const unsigned empty = n-__builtin_popcount(x);
            a = v[x] * (1+4*empty);
            b = v[x] * (2*empty);
            for (unsigned i = 0; i < n; ++i) {
                if ((x >> i) & 1)
                    mpz_addmul_ui(a.get_mpz_t(),v[x ^ ((6U<<i)%m)].get_mpz_t(),4);
                b += v[x ^ ((3U<<i)%m)];
            }
            w[x] = a + (b << (bits+1));
        }
        w.swap(v);
    }
    Z p = 0, r = 0;
    for (unsigned x = 0; x < m; ++x) {
        mpz_addmul(p.get_mpz_t(),v[x].get_mpz_t(),v[x].get_mpz_t());
        mpz_addmul(r.get_mpz_t(),v[x].get_mpz_t(),v[x^(3U%m)].get_mpz_t());
    }
    Z mask = (Z(1) << bits) - 1;
    Z prev = 0, prevp = 0, prevr = 0;
    unsigned changes = 0, cut = 0, boxes = 0;
    Z mass;
    for (unsigned i = 0; i <= 2*k+1; ++i) {
        Z c = p & mask, d = r & mask;
        p >>= bits;
        r >>= bits;
        if (i == 0) {
            Z x;
            mpz_ui_pow_ui(x.get_mpz_t(),1+4*n,2*k);
            require(d == c && c == m*x);
        }
        if (i <= 2*k) require(c >= d && d > 0);
        else require(c == 0 && d == 0);
        if (i >= 2 && i <= 2*k) {
            require(d*prevp < prevr*prev);
            ++boxes;
        }
        if (d < prev && !changes) {
            ++changes;
            cut = i;
            mass = prev;
        }
        if (changes) require(d <= prev);
        prevp = prev;
        prev = c;
        prevr = d;
    }
    require(changes == 1 && p == 0 && r == 0);
    std::cout << n << ' ' << k << ' ' << cut << ' ' << boxes << ' '
              << mpz_fdiv_ui(mass.get_mpz_t(),1000000007) << std::endl;
}

int main(int argc,char** argv) {
    require(argc > 1 && argc%2 == 1);
    for (int i = 1; i+1 < argc; i+=2) run(std::stoul(argv[i]),std::stoul(argv[i+1]));
}
