// Moving one directed step through a marked walk for the periodic chain.
// Compile as C++17 and link GMP. No floating-point arithmetic is used.
#include <gmpxx.h>
#include <algorithm>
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
    std::vector<unsigned> empty, voter;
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
            unsigned z = (x >> i) & 1U ? x ^ (1U << i) ^ (1U << ((i+1) % n)) : x;
            check(orbit[z] != none, "directed step");
            row.voter.push_back(orbit[z]);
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


// Split a path at the directed step. The two pieces are free walks.
// The left piece can be reversed since the free step matrix is symmetric.
Integer directed(const std::vector<Row>& rows, const Layer& left, const Layer& right) {
    Integer total = 0, term, factor;
    for (std::size_t i = 0; i < rows.size(); ++i) {
        term = 0;
        for (auto j : rows[i].voter) term += right[j];
        factor = rows[i].weight * left[i];
        mpz_addmul(total.get_mpz_t(), term.get_mpz_t(), factor.get_mpz_t());
    }
    return total;
}

Integer mass(const std::vector<Row>& rows, const Layer& a) {
    Integer sum = 0;
    for (std::size_t i = 0; i < rows.size(); ++i)
        mpz_addmul_ui(sum.get_mpz_t(), a[i].get_mpz_t(), rows[i].weight);
    return sum;
}

Layer unpack(Integer v, unsigned k, unsigned bits) {
    Layer p(k+1);
    for (auto& c : p) {
        mpz_fdiv_r_2exp(c.get_mpz_t(), v.get_mpz_t(), bits);
        check(c > 0, "positive count");
        v >>= bits;
    }
    check(v == 0, "degree");
    return p;
}

void run(unsigned n, unsigned k, bool details) {
    check(n >= 3 && n <= 18 && k >= 2 && k <= n*n, "size or length");
    const auto rows = transitions(n);
    // At most 4n choices per step, including the directed step.
    Integer base;
    mpz_ui_pow_ui(base.get_mpz_t(),4*n,k);
    base <<= n-1;
    const unsigned bits = mpz_sizeinbase(base.get_mpz_t(),2);
    std::vector<Layer> table(k+1, Layer(rows.size()));
    for (auto& v : table[0]) v = 1;
    for (unsigned t = 1; t <= k; ++t)
        advance(rows,table[t-1],table[t],bits);
    const Layer p = unpack(mass(rows,table[k]),k,bits);
    const Layer b = unpack(n*mass(rows,table[k-1]),k-1,bits);
    Layer prev, first, sum(k);
    unsigned down = 0, up = 0, ties = 0, later = 0;
    Integer mark = 0;
    for (unsigned i = 0; i < k; ++i) {
        const Layer q = unpack(directed(rows,table[i],table[k-1-i]),k-1,bits);
        if (i == 0) first = q;
        check(q[0] == p[0], "constant term");
        if (i == k-1) check(q == b, "terminal identity");
        for (unsigned j = 0; j < k; ++j) {
            if (!i) check(q[j]+b[j]+(j+1 < k ? b[j+1] : Integer(0)) == p[j+1],
                          "initial identity");
            if (details) std::cout << n << ' ' << k << ' ' << i << ' ' << j << ' ' << q[j] << '\n';
            sum[j] += q[j];
            if (j && i) {
                later += q[j] > first[j];
                if (prev[j] < q[j]) ++up;
                else if (prev[j] > q[j]) ++down;
                else ++ties;
            }
            mark = (mark*257+q[j])%1000000007;
        }
        prev = q;
    }
    for (unsigned j = 0; j < k; ++j)
        check(2*sum[j] == (j+1)*p[j+1], "derivative");
    check(down+up+ties == (k-1)*(k-1), "comparison count");
    if (n >= 4) check(!up && !later, "directed comparison");
    std::cerr << "N=" << n << " k=" << k << " orbits=" << rows.size()
              << " down=" << down << " ties=" << ties << " up=" << up
              << " above_first=" << later << " checksum=" << mark << std::endl;
}
}

int main(int argc, char** argv) try {
    check(argc >= 2,"usage: move SIZE ... or move --show SIZE LENGTH");
    if (std::string(argv[1]) == "--show") {
        check(argc == 4,"expected a size and length");
        run(std::stoul(argv[2]),std::stoul(argv[3]),true);
    } else {
        for (int i = 1; i < argc; ++i) {
            unsigned n = std::stoul(argv[i]);
            run(n,n*n,false);
        }
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
