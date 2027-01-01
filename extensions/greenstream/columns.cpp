// Expand one right-hand side through k inverse steps. Requires GMP.
#include <gmp.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

struct Integer {
    mpz_t x;
    Integer() { mpz_init(x); }
    ~Integer() { mpz_clear(x); }
    Integer(const Integer&) = delete;
    Integer& operator=(const Integer&) = delete;
    operator mpz_ptr() { return x; }
};

struct Edge { unsigned to, bit, multiplicity; };
struct Row {
    unsigned size, occupied;
    std::vector<Edge> flips;
};

void check(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}

unsigned number() {
    unsigned x;
    check(bool(std::cin >> x), "missing table input");
    return x;
}

#include "proposal.hpp"

int main(int argc, char** argv) try {
    bool propose=argc==2 && std::string(argv[1])=="--propose";
    check(argc==1 || propose, "usage: columns [--propose]");
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    unsigned n=number(), k=number(), m=number(), d=number();
    check(n>=3 && n<=24 && k>0 && k<=n && m>0 && m<=(1u<<n)
          && d==2*m*k, "dimensions");
    std::vector<Row> data(m);
    unsigned sum=0;
    for (auto& row : data) {
        row.size=number();
        row.occupied=number();
        unsigned count=number();
        check(row.size && row.size<=n && row.occupied<=n && count<=n, "bad row");
        sum+=row.size;
        unsigned total=0, active=0;
        for (unsigned j=0; j<count; ++j) {
            Edge e{number(),number(),number()};
            check(e.to<m && e.bit<2 && e.multiplicity && e.multiplicity<=n, "bad edge");
            total+=e.multiplicity;
            active+=e.multiplicity*e.bit;
            row.flips.push_back(e);
        }
        check(total==n && active==row.occupied, "wrong flip count");
    }
    check(sum==(1u<<(n-1)), "wrong sector size");

    if (propose) {
        std::string extra;
        check(!(std::cin >> extra), "extra input");
        proposal::run(n,data);
        check(bool(std::cout.flush()), "output error");
        return 0;
    }

    // For stage j record the coefficient at degree d-2*j-ell.
    // Keep only the preceding two orders. Each update solves a
    // coefficient of (y^2 I+y V+Z) w_j = w_(j-1) exactly.
    std::vector<Integer> recent(k*m), earlier(k*m), combo(m), now(m);
    Integer q, result;
    std::string token;
    for (unsigned ell=0; ell<=d; ++ell) {
        check(bool(std::cin >> token) && mpz_set_str(q,token.c_str(),16)==0,
              "invalid coefficient");
        for (unsigned j=1; j<=k; ++j) {
            unsigned base=(j-1)*m;
            for (unsigned i=0; i<m; ++i) {
                mpz_set(combo[i], recent[base+i]);
                mpz_addmul_ui(combo[i], earlier[base+i], n);
            }
            for (unsigned i=0; i<m; ++i) {
                auto& v=now[i];
                auto& row=data[i];
                if (j==1) mpz_set(v,q);
                mpz_submul_ui(v,combo[i],row.occupied);
                mpz_submul_ui(v,recent[base+i],row.occupied);
                for (const auto& e : row.flips) {
                    auto& x=e.bit ? combo[e.to] : recent[base+e.to];
                    if (e.multiplicity==1) mpz_add(v,v,x);
                    else mpz_addmul_ui(v,x,e.multiplicity);
                }
                if (ell+2*j>d) check(mpz_sgn(v.x)==0, "nonzero tail");
            }
            for (unsigned i=0; i<m; ++i) {
                mpz_swap(earlier[base+i],recent[base+i]);
                mpz_set(recent[base+i],now[i]);
            }
        }
        if (ell+2*k<=d) {
            mpz_set_ui(result,0);
            for (unsigned i=0; i<m; ++i) mpz_addmul_ui(result,now[i],data[i].size);
            std::vector<char> str(mpz_sizeinbase(result,16)+3);
            std::cout << mpz_get_str(str.data(),16,result) << '\n';
        }
    }
    check(!(std::cin >> token), "extra input");
    check(bool(std::cout.flush()), "output error");
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
