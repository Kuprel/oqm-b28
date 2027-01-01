// Integer bounds for the conditional overlaps, bond expectations and partial charges.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Int = __int128_t;
using Nat = __uint128_t;
constexpr unsigned shift = 65;
constexpr Nat width = Nat(1) << shift;
constexpr std::uint64_t limit = std::uint64_t(1) << 47;

void require(bool ok, const char *msg) {
    if (!ok) throw std::runtime_error(msg);
}

Nat read(std::istream &f) {
    unsigned char buf[16];
    f.read(reinterpret_cast<char *>(buf), 16);
    require(f.good(), "truncated input");
    Nat s = 0;
    for (unsigned j = 16; j > 0; --j) s = 256*s + buf[j-1];
    require(s < (Nat(1) << 127), "negative word");
    return s;
}

struct Box {
    std::uint64_t lo;
    std::uint64_t hi;
};

struct Sum {
    Int lo = 0;
    Int hi = 0;
    Int weight = 0;

    void add(Box x, Box y, bool odd) {
        const Int a = Int(x.lo)*y.lo;
        const Int b = Int(x.hi)*y.hi;
        lo += odd ? -b : a;
        hi += odd ? -a : b;
        weight += b;
    }
};

std::int64_t rate(Int a, Int b) {
    require(a >= 0 && b > 0, "nonpositive lower bound or denominator");
    require(a <= 2*b, "unexpected ratio");
    Int q = a / b;
    for (unsigned j = 0; j < 6; ++j) {
        a = 10 * (a % b);
        q = 10*q + a/b;
    }
    return std::int64_t(q);
}

void check(unsigned n, std::istream &w, std::istream &z) {
    require(2 <= n && n <= 25, "unsupported size");
    require(read(w) == n, "wrong dimension");
    const Nat p=read(w), h=read(w);
    read(w);
    require(h < p && p+h < (Nat(1)<<96), "invalid parameter interval");
    const Int tb = Int((p-h)>>56);
    const Int tu = Int((p+h)>>56) + 1;
    auto mul_t = [](Int tb, Int a) {
        require(a >= 0, "unexpected negative score");
        return tb*(a>>40)+((tb*(a% (Int(1)<<40)))>>40);
    };
    const unsigned d = 1u << n;
    std::vector<Box> x(d);
    Int norm = 0;
    for (unsigned k = 0; k < d; ++k) {
        const Nat c = read(w), r = read(z);
        require(r < width && c >= r && c > 0, "amplitude out of range");
        const Nat a = (c-r) / width;
        const Nat b = (c+r-1) / width + 1;
        require(b <= limit, "amplitude out of range");
        x[k] = {std::uint64_t(a), std::uint64_t(b)};
        norm += Int(b)*b;
    }
    require(z.peek() == EOF, "trailing data");
    Int slope = norm, bond = norm;
    std::int64_t prefix = 1000000, paired = 1000000;
    std::int64_t charge = 1000000;
    std::uint64_t fails = 0;
    auto positive_rate = [](Int a, Int b) -> std::int64_t {
        require(a > 0, "nonpositive averaged charge");
        return rate(std::min(a,b),b);
    };
    struct Charge {
        Int sum, high, mass, small;
    };
    std::vector<Charge> charges(d/2);
    auto leaf = [](Box x) {
        return Charge{0, 0, Int(x.hi)*x.hi, Int(x.lo)*x.lo};
    };
    std::vector<Int> lower(n), upper(n);
    std::uint64_t count = 0;
    int minimum = 100, occupied = 1000;
    std::uint64_t occ_count = 0;
    for (unsigned i = 0; i < n; ++i) {
        const unsigned bit = 1u << i;
        const unsigned mask = (7u * bit) % d;
        Int total = 0, occ = 0;
        Int full=0;
        Sum triple;
        for (unsigned start = 0; start < d; start += 2*bit) {
            Sum score, selected;
            for (unsigned k = 0; k < bit; ++k) {
                const unsigned a = start + k;
                const bool odd = __builtin_parity(k);
                score.add(x[a], x[a+bit], odd);
                if (k >= bit/2 && i > 0)
                    selected.add(x[a], x[a+bit], !odd);
                triple.add(x[a], x[a^mask], odd);
            }
            if (i > 0) {
                occ += selected.lo;
                ++occ_count;
                require(selected.lo > 0, "occupied sign failed");
                occupied = std::min(occupied, int(rate(selected.lo, selected.weight) / 1000));
            }
            const unsigned idx = start/(2*bit);
            const Charge left  = i ? charges[2*idx]   : leaf(x[start]);
            const Charge right = i ? charges[2*idx+1] : leaf(x[start+1]);
            charges[idx] = {left.sum + right.sum + 2*mul_t(tb, score.lo) - 4*selected.hi,
                            left.high + right.high + 2*(mul_t(tu, score.hi)+1) - 4*selected.lo,
                            left.mass + right.mass, left.small + right.small};
            full += charges[idx].sum;
            auto &s = charges[idx];
            if (s.sum <= 0) {
                require(s.high < 0, "ambiguous sign of conditional charge");
                ++fails;
                prefix = std::min(prefix, -1-rate(-s.sum,s.small));
            } else {
                prefix = std::min(prefix, positive_rate(s.sum,s.mass));
            }
            if (idx%2)
                paired = std::min(paired,positive_rate(s.sum+charges[idx-1].sum,
                                                       s.mass+charges[idx-1].mass));
            ++count;
            require(score.lo > 0 && score.weight > 0, "conditional sign failed");
            minimum = std::min(minimum, int(rate(score.lo, score.weight) / 10000));
            total += score.lo;
            upper[i] += score.hi;
        }
        charge = std::min(charge, positive_rate(full, norm));
        slope = std::min(slope, 2*total);
        if (i > 0) bond = std::min(bond, 2*total + 4*occ);
        lower[i] = total - triple.hi;
        upper[i] -= triple.lo;
    }
    Sum last;
    for (unsigned k = 0; k < d; ++k) last.add(x[k], x[k], __builtin_parity(k));
    slope = std::min(slope, last.lo);
    Sum end;
    for (unsigned k = d/2; k < d; ++k) end.add(x[k], x[k], !__builtin_parity(k));
    require(end.lo > 0, "occupied end failed");
    occupied = std::min(occupied, int(rate(end.lo, end.weight) / 1000));
    ++occ_count;
    bond = std::min(bond,last.lo+2*end.lo);
    require(bond > 0, "bond failed");
    require(count == d-1, "wrong number of suffixes");
    require(occ_count == d/2, "wrong number of cases");
    require(slope > 0, "slope failed");
    Int gap = norm;
    if (n >= 3) {
        for (unsigned i = 0; 2*i+1 < n; ++i)
            gap = std::min(gap, lower[i] - upper[n-1-i]);
        require(gap > 0, "reflected order failed");
    }
    Int core = Int(x[0].lo)*x[0].lo;
    for (unsigned bit=1; bit<d; bit*=2) {
        Int s=0;
        for (unsigned a=bit; a<d; a+=2*bit) s+=x[a].lo;
        const Int count=d/(2*bit);
        const Int avg=s/count;
        core += avg*avg*count;
    }
    require(core <= norm, "invalid core");
    Int single=0;
    for (unsigned bit=1; bit<d; bit*=2) single+=x[bit].lo;
    const Int top=Int(x[0].hi)*x[0].hi*(n+1);
    const Int bottom=(x[0].hi+single)*(x[0].hi+single);
    const std::int64_t proportion=rate(core, norm);
    const std::int64_t threshold=std::int64_t((1000000*top+top+bottom-1)/(top+bottom));
    require(proportion>threshold, "not enough core mass");
    std::cout << n << ' ' << count << ' ' << minimum << ' ' << rate(slope, norm)
              << ' ' << (n == 2 ? -1 : rate(gap, norm)) << ' ' << occ_count << ' ' << occupied
              << ' ' << proportion << ' ' << threshold << ' ' << rate(bond,norm) << ' ' << prefix << ' ' << charge << ' ' << fails << ' ' << paired << '\n';
}
}

int main(int argc, char **argv) {
    try {
        require(argc == 3 || argc == 4, "usage: sector n w [z]");
        const unsigned n = std::stoul(argv[1]);
        require(2 <= n && n <= 25, "unsupported size");
        std::ifstream w(argv[2], std::ios::binary);
        std::ifstream z(argc == 4 ? argv[3] : argv[2], std::ios::binary);
        if (argc == 3) z.seekg(64 + (32u << n));
        check(n, w, z);
        if (argc == 4) require(w.peek() == EOF, "trailing data");
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
