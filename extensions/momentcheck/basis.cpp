// Exact angular bounds for all partial Walsh transforms.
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

struct Ratio {
    Int p = 0;
    Int q = 1;
    void add(Int a, Int b) {
        if (a*q > b*p) {
            p=a;
            q=b;
        }
    }
};

std::int64_t rate(Int a, Int b) {
    require(a >= 0 && b > 0, "invalid ratio");
    return std::int64_t((a*1000000)/b);
}

void check(unsigned n, std::istream &w, std::istream &z) {
    require(read(w)==n,"wrong dimension");
    for (unsigned j=0; j<3; ++j) read(w);
    unsigned d=1u<<n;
    std::vector<Int> v(d);
    Int error=0, total=0;
    for (auto &x:v) {
        x=Int(read(w));
        Int e=Int(read(z));
        require(x>0 && x<=(Int(1)<<112) && e>=0 && e<=x,"invalid coordinate");
        total+=x;
        error+=e;
        require(total+error<(Int(1)<<126),"total too large");
    }
    require(z.peek()==EOF,"trailing data");
    for (unsigned i=0;i<n;++i) {
        const unsigned k=1u<<i;
        Ratio neg,pos;
        for (unsigned base=0; base<d; base+=2*k) {
            for (unsigned a=base; a<base+k; ++a) {
                const Int x=v[a], y=v[a+k];
                v[a]=x+y;
                v[a+k]=x-y;
            }
            for (unsigned a=base; a<base+k; ++a) {
                Int x=v[a], y=v[a^(2*k-1)];
                require(x>error,"first coordinate too small");
                Int q=(x-error)>>shift;
                require(q>0,"first coordinate rounds to zero");
                if (y+error>0) pos.add(((y+error-1)>>shift)+1,q);
                if (-y+error>0) neg.add(((-y+error-1)>>shift)+1,q);
            }
        }
        require(neg.p<neg.q,"rotation requires more than 45 degrees");
        require(neg.p*pos.p<neg.q*pos.q,"sector too wide");
        require(v[2*k-1]>error,"wrong sign at the vacuum");
        const Int vl=(v[0]-error)>>shift, vu=((v[0]+error-1)>>shift)+1;
        const Int wl=(v[2*k-1]-error)>>shift, wu=((v[2*k-1]+error-1)>>shift)+1;
        require(neg.p*vu<neg.q*wl && pos.p*wu<pos.q*vl,"angle failure");
        require(pos.p<1000000*pos.q,"unexpected slope");
        const auto low = rate(neg.p,neg.q)+1, high = rate(pos.p,pos.q)+1;
        const auto start = rate(wl,vu), stop = rate(wu,vl)+1;
        require(low<start && stop*Int(high)<Int(1000000000000),"lost margin to rounding");
        std::cout << n << ' ' << i << ' ' << low << ' ' << high
                  << ' ' << start << ' ' << stop << '\n';
    }
}
}

int main(int argc, char **argv) {
    try {
        require(argc == 3 || argc == 4, "usage: basis n w [z]");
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
