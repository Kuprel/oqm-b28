// Propose a polynomial for use with the independent column recurrence.
// Requires GMP, a 64-bit unsigned long and unsigned __int128.
#pragma once
#include <limits>
#include <random>

namespace proposal {
using Word = unsigned long;
using Wide = unsigned __int128;
using Vec = std::vector<Word>;
static_assert(std::numeric_limits<Word>::digits == 64);

Word inverse(Word x, Word p) {
    Word r=1;
    for (Word e=p-2; e; e >>= 1) {
        if (e&1) r=Wide(r)*x%p;
        x=Wide(x)*x%p;
    }
    return r;
}

// Descending coefficients of the shortest scalar recurrence seen so far.
Vec recurrence(const Vec& a, Word p, unsigned d) {
    Vec c{1}, old{1};
    unsigned length=0, shift=1;
    Word inv=1;
    for (unsigned i=0; i<a.size(); ++i) {
        Wide sum=0;
        for (unsigned j=0; j<=length; ++j) sum+=Wide(c[j])*a[i-j];
        Word residue=sum%p;
        if (residue) {
            Word scale=Wide(p-residue)*inv%p;
            bool longer=2*length<=i;
            Vec saved;
            if (longer) {
                saved=c;
                length=i+1-length;
                check(length<=d, "recurrence too long");
                c.resize(length+1);
            }
            check(shift+old.size()<=c.size(), "invalid update size");
            for (unsigned j=0; j<old.size(); ++j) {
                Word& z=c[j+shift];
                z=(z+Wide(scale)*old[j])%p;
            }
            if (longer) {
                old=std::move(saved);
                inv=inverse(residue,p);
                shift=0;
            }
        }
        ++shift;
    }
    return c;
}

// Project successive columns of [[-V,-Z],[I,0]]^j [1,0]^T.
Vec moments(unsigned n, const std::vector<Row>& rows, Word p) {
    unsigned m=rows.size();
    Vec a(4*m), r(m,1), s(m), v(m), combo(m), test(2*m);
    std::mt19937_64 rng(20270101);
    for (auto& x:test) x=rng()%p;
    for (auto& x:a) {
        Wide sum=0;
        for (unsigned i=0; i<m; ++i) {
            sum+=Wide(test[i])*r[i]+Wide(test[m+i])*s[i];
            combo[i]=r[i]+n*s[i];
        }
        x=sum%p;
        for (unsigned i=0; i<m; ++i) {
            const auto& row=rows[i];
            Word t=((n+2)*p-combo[i]-r[i])*row.occupied;
            for (auto e:row.flips)
                t+=(e.bit ? combo[e.to] : r[e.to])*e.multiplicity;
            v[i]=t%p;
        }
        s.swap(r);
        r.swap(v);
    }
    return a;
}

void run(unsigned n, const std::vector<Row>& rows) {
    unsigned d=2*rows.size();
    check(n<=20 && rows.size()<=(1u<<19), "proposal size");
    std::vector<Integer> r(d+1);
    Integer modulus, prime;
    mpz_set_ui(modulus,1);
    mpz_set_ui(prime,1ul<<49);
    // Conservative row-sum estimate on the complex unit circle.
    unsigned bits=0;
    for (unsigned x=(2*n+1)*(n+1); x; x >>= 1) ++bits;
    unsigned count=1+bits*rows.size()/49;
    for (unsigned trial=0, hit=0; hit<count; ++trial) {
        check(trial<count+16, "too many short recurrences");
        mpz_nextprime(prime,prime);
        Word p=mpz_get_ui(prime);
        check(p<(1ul<<50), "large modulus");
        Vec c=recurrence(moments(n,rows,p),p,d);
        if (c.size()!=d+1) continue;
        Word inv=inverse(mpz_fdiv_ui(modulus,p),p);
        for (unsigned j=0; j<=d; ++j) {
            Word delta=c[j]+p-mpz_fdiv_ui(r[j],p);
            mpz_addmul_ui(r[j],modulus,Wide(delta)*inv%p);
        }
        mpz_mul_ui(modulus,modulus,p);
        ++hit;
    }
    for (unsigned j=d+1; j>0;) {
        auto& x=r[--j];
        std::vector<char> buf(mpz_sizeinbase(x.x,16)+2);
        std::cout << mpz_get_str(buf.data(),16,x) << '\n';
    }
}
} // namespace proposal
