// Count the two directions separately. A set bit denotes occupation.
// GMP packs the first index into digits within each fixed second index.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using Word = unsigned;
using Vec = std::vector<Z>;
struct Row {
    int size;
    std::vector<int> plain, direct, reverse;
};

static void check(bool ok) {
    if (!ok) throw std::runtime_error("failed exact comparison");
}

static std::vector<Row> ring(int n) {
    const Word m = Word(1) << n;
    std::vector<int> id(m, -1);
    std::vector<Word> basis;
    std::vector<Row> rows;
    for (Word x = 1; x < m; ++x) {
        if (!__builtin_parity(x) || id[x] >= 0) continue;
        int count = 0;
        Word t = x;
        do {
            id[t] = static_cast<int>(rows.size());
            ++count;
            t = ((t * 2) & (m - 1)) + (t >> (n - 1));
        } while (t != x);
        basis.push_back(x);
        rows.push_back({count, {}, {}, {}});
    }
    for (size_t i = 0; i < rows.size(); ++i) {
        Word x = basis[i];
        for (int j = 0; j < n; ++j) {
            Word a = Word(1) << j, b = Word(1) << ((j+1) % n);
            Word c = Word(1) << ((j+2) % n);
            if (x & a) {
                rows[i].plain.push_back(id[x ^ b ^ c]);
                rows[i].direct.push_back(id[x ^ a ^ b]);
            } else {
                rows[i].plain.push_back(i);
                rows[i].direct.push_back(i);
                rows[i].reverse.push_back(i);
                rows[i].reverse.push_back(id[x ^ a ^ b]);
            }
        }
    }
    return rows;
}

struct Code {
    const int n, limit;
    const unsigned long bits, across;
    const std::vector<Row> rows;
    const Z mask;
    Vec v, tmp;
    Code(int n, int limit, int k)
      : n(n), limit(limit),
        bits(n + k * mpz_sizeinbase(Z(4*n).get_mpz_t(), 2)),
        across(bits * (limit+1)), rows(ring(n)), mask((Z(1) << bits) - 1),
        v(rows.size(), Z(1)), tmp(rows.size()) {}

    void step() {
        Z t;
        for (size_t i = 0; i < v.size(); ++i) {
            const Row& w = rows[i];
            Z& h = tmp[i];
            h = 0;
            for (int r : w.plain) h += v[r];
            t = 0;
            for (int r : w.direct) t += v[r];
            h += t << bits;
            mpz_fdiv_r_2exp(h.get_mpz_t(), h.get_mpz_t(), across);
        }
        v.swap(tmp);
    }
    void reverse_add(const Vec& prev) {
        Z h;
        for (size_t i = 0; i < v.size(); ++i) {
            h = 0;
            for (int r : rows[i].reverse) h += prev[r];
            v[i] += h;
        }
    }
    Z total() const {
        Z a;
        for (size_t i = 0; i < v.size(); ++i)
            mpz_addmul_ui(a.get_mpz_t(),v[i].get_mpz_t(),rows[i].size);
        return a;
    }
};

static void test(int n, bool full, bool central) {
    check(n >= 3 && n <= 20);
    const int K = n*n*(1+int(central));
    const int L = full ? K : 2*(K+int(central))/25;
    const Z M = Z(1) << (n-1);
    Code op(n,L,K);
    std::vector<Vec> p(L+1,Vec(op.rows.size()));
    p[0] = op.v;
    int64_t box = 0, eq = 0, order = 0;
    Vec out((L+1)*(L+1));
    auto c = [&](int i, int j) -> Z& { return out[i*(L+1)+j]; };
    Z top = M;
    for (int k = 1; k <= K; ++k) {
        top *= n;
        const int h = full ? k : 2*(k+int(central))/25;
        for (int j = std::min(k,L); j >= 0; --j) {
            op.v.swap(p[j]);
            op.step();
            if (j) op.reverse_add(p[j-1]);
            if (j <= h) {
                Z a = op.total();
                for (int i = 0; i <= std::min(k-j,h); ++i) {
                    c(i,j) = a & op.mask;
                    a >>= op.bits;
                }
                if (full) check(a == 0);
            }
            op.v.swap(p[j]);
        }
        Z col = top;
        for (int i = 0; i <= h; ++i) {
            check(c(i,0) == col);
            col *= k-i;
            col /= i+1;
            for (int j = 0; j <= std::min(k-i,h); ++j) {
                check(c(i,j) > 0 && c(i,j) == c(j,i));
                ++eq;
                if (i && j) {
                    check(c(i,j) * i < c(i-1,j) * (k+1-i));
                    ++order;
                    check(c(i,j)*c(i-1,j-1) < c(i-1,j)*c(i,j-1));
                    ++box;
                }
            }
        }
    }
    std::cout << n << ' ' << K << ' ' << L << ' ' << op.rows.size()
              << ' ' << eq << ' ' << order << ' ' << box << ' '
              << mpz_fdiv_ui(c(L,0).get_mpz_t(),1000000007)
              << ' ' << mpz_fdiv_ui(c(L/2,L/2).get_mpz_t(),1000000007) << std::endl;
}
int main(int argc, char** argv) {
    if (argc < 3 || (std::string(argv[1]) != "all" && std::string(argv[1]) != "window" && std::string(argv[1]) != "central"))
        throw std::invalid_argument("usage: colors all|window|central N ...");
    for (int i = 2; i < argc; ++i) test(std::stoi(argv[i]),std::string(argv[1]) == "all", std::string(argv[1]) == "central");
}
