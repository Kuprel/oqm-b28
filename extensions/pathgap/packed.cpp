// Exact walk counts and endpoint ratios for the periodic chain.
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

// A panel stores the same consecutive degrees for every orbit. Within each
// row use little-endian GMP limbs, with w limbs per coefficient. Increase w
// with the length. For a step to length k, the number of paths across *all*
// starting states is at most 2^(n-1) (4n)^k. Taking w from that bound rules
// out carries across digits, even in the weighted total and every partial sum.
using Limb = mp_limb_t;
using Panel = std::vector<Limb>;
constexpr unsigned width = 16;

void widen(Panel& v, std::size_t digits, unsigned old, unsigned w) {
    check(w > old && old > 0 && v.size() == digits*old, "panel dimensions");
    Panel a(digits*w);
    for (std::size_t i = 0; i < digits; ++i)
        std::copy_n(v.data()+i*old,old,a.data()+i*w);
    v.swap(a);
}

void report(unsigned n, const std::vector<Row>& rows, const Layer& p,
            unsigned strict, std::ostream& log) {
    const unsigned depth = n*n;
    check(p.size() == depth+1, "last row size");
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
    log << "N=" << n << " orbits=" << rows.size() << " lengths=" << depth
        << " equal=" << depth << " strict=" << strict
        << " split=" << split << " last_mod_1000000007=" << p[depth] % 1000000007UL
        << std::endl;
}

// Overwrite panels from low to high degree. At a panel boundary remember
// one marked subtotal per orbit. It is the contribution from the previous
// panel to the first digit of the new panel. No later operation needs the
// old panel, so only one extra panel is required to advance all orbits.
Layer stream_step(std::vector<Panel>& v, const std::vector<Row>& rows,
                  unsigned w, unsigned k) {
    const std::size_t pitch = width*w;
    const std::size_t size = rows.size();
    if (k == v.size()*width) v.emplace_back(size*pitch,0);
    check(v.size() == k/width+1, "panel count");
    Panel carry(size*w), fresh(size*pitch), jump(pitch), sum(pitch);
    Layer p(k+1);
    unsigned index = 0;
    for (auto& panel : v) {
        check(panel.size() == size*pitch, "panel size");
        std::fill(sum.begin(),sum.end(),0);
        for (std::size_t i = 0; i < size; ++i) {
            auto dst = fresh.data()+i*pitch;
            auto src = panel.data()+i*pitch;
            auto tag = carry.data()+i*w;
            const Row& r = rows[i];
            check(!mpn_mul_1(dst,src,pitch,r.idle), "idle overflow");
            for (auto j : r.occupied)
                check(!mpn_add_n(dst,dst,panel.data()+j*pitch,pitch), "ordinary overflow");
            std::copy_n(dst,pitch,jump.data());
            check(!mpn_addmul_1(jump.data(),src,pitch,r.idle), "marked stay overflow");
            for (auto j : r.empty)
                check(!mpn_add_n(jump.data(),jump.data(),panel.data()+j*pitch,pitch),
                      "marked overflow");
            check(!mpn_add_n(dst,dst,tag,w), "boundary sum overflow");
            check(!mpn_add_n(dst+w,dst+w,jump.data(),pitch-w), "combined overflow");
            std::copy_n(jump.data()+pitch-w,w,tag);
            check(!mpn_addmul_1(sum.data(),dst,pitch,r.weight), "total overflow");
        }
        panel.swap(fresh);
        for (unsigned i = 0; i < width; ++i, ++index) {
            Integer x;
            mpz_import(x.get_mpz_t(),w,-1,sizeof(Limb),0,GMP_NAIL_BITS,sum.data()+i*w);
            if (index <= k) {
                check(x > 0, "missing degree");
                p[index] = std::move(x);
            } else check(x == 0, "excess degree");
        }
    }
    check(std::all_of(carry.begin(),carry.end(),[](Limb x){ return x == 0; }),
          "excess panel");
    return p;
}

void stream(unsigned n, const std::vector<Row>& rows, unsigned bits) {
    const unsigned depth = n*n, even = depth+(n%2);
    unsigned w = 1, strict = 0, ratios = 0, final_pair = 0;
    std::vector<Panel> v;
    v.emplace_back(rows.size()*width,0);
    for (std::size_t i = 0; i < rows.size(); ++i) v[0][i*width] = 1;
    Integer base = 1UL << (n-1), bound = base;
    Layer previous(1,base);
    for (unsigned k = 1; k <= even+2; ++k) {
        bound *= 4*n;
        const unsigned limbs = mpz_size(bound.get_mpz_t());
        if (limbs > w) {
            for (auto& panel : v) widen(panel,rows.size()*width,w,limbs);
            w = limbs;
        }
        Layer p = stream_step(v,rows,w,k);
        base *= n;
        check(p[0] == base && p[1] == 2*k*base, "stream base coefficients");
        if (k <= depth) {
            for (unsigned j = 1; j < k; ++j) {
                check((j+1)*p[j+1] < (2*k-j)*p[j], "stream adjacent comparison");
                ++strict;
            }
        }
        const unsigned steps = compare(previous,p,n);
        if (k <= depth+1) ratios += steps;
        if (k >= even+1) final_pair += steps;
        if (k == depth) {
            print_table(n,p);
            report(n,rows,p,strict,std::cerr);
        }
        if (k == depth+1) {
            check(2*ratios == depth*(depth+1), "stream fraction count");
            std::cerr << "N=" << n << " lengths=" << depth << " ratios=" << ratios
                      << " last_mod_1000000007=" << p.back() % 1000000007UL << std::endl;
        }
        previous.swap(p);
    }
    check(final_pair == 2*even+1, "last comparison count");
    std::cerr << "N=" << n << " orbits=" << rows.size() << " even=" << even
              << " strict=" << final_pair << " bits=" << bits
              << " last_mod_1000000007=" << previous.back() % 1000000007UL << std::endl;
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
    report(n,rows,p,strict,std::cout);
}

void run(unsigned n, const std::string& mode) {
    const bool table = mode == "--both" || mode == "--counts";
    check(n >= 3 && n <= 22, "supported range");
    const auto rows = transitions(n);
    const unsigned length = n*n + (n % 2);
    // There are at most 4n choices per step even if every mark is allowed.
    // This upper bound on the total count prevents carries between coefficients.
    Integer bound;
    mpz_ui_pow_ui(bound.get_mpz_t(), 4*n, length+2);
    bound <<= n-1;
    const unsigned bits = mpz_sizeinbase(bound.get_mpz_t(), 2);
    if (mode == "--stream") return stream(n,rows,bits);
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
          mode == "--joint" || mode == "--chart" || mode == "--stream",
          "choose --counts, --endpoints, --all, --both, --joint, --stream, or --chart");
    for (int i = 2; i < argc; ++i) {
        std::size_t pos = 0;
        const auto n = std::stoul(argv[i], &pos);
        check(pos == std::string(argv[i]).size() && 3 <= n && n <= 22, "supported range");
        run(static_cast<unsigned>(n),mode);
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
