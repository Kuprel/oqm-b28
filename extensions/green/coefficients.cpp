// Exact coefficient check on odd periodic configurations, modulo rotation.
// c++ -O3 -std=c++17 coefficients.cpp -lgmp -o coefficients
#include <gmp.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using std::vector;
struct Z {
    mpz_t x;
    Z() { mpz_init(x); }
    ~Z() { mpz_clear(x); }
    Z(const Z&) = delete;
    Z& operator=(const Z&) = delete;
    operator mpz_ptr() { return x; }
    operator mpz_srcptr() const { return x; }
};
static void check(bool condition, const char *msg) {
    if (!condition) throw std::runtime_error(msg);
}
// Enclose z by [mantissa,mantissa+1] * 2^shift. When the two
// product intervals overlap, compare the exact products instead.
struct Head { uint64_t mantissa; unsigned shift; };
static Head head(mpz_srcptr z,mpz_ptr t) {
    unsigned bits=mpz_sizeinbase(z,2);
    unsigned shift=bits > 30 ? bits-30 : 0;
    if (shift==0) return {mpz_get_ui(z),0};
    mpz_fdiv_q_2exp(t,z,shift);
    return {mpz_get_ui(t),shift};
}
static bool compare_products(mpz_srcptr a,mpz_srcptr b,mpz_srcptr c,mpz_srcptr d,
                             Head hb,Head hd,mpz_ptr t,mpz_ptr u) {
    if (mpz_sgn(c)==0 || mpz_sgn(d)==0) return true;
    if (mpz_sgn(a)==0 || mpz_sgn(b)==0) return false;
    Head ha=head(a,t),hc=head(c,t);
    unsigned x=ha.shift+hb.shift, y=hc.shift+hd.shift;
    if (x<=y+3 && y<=x+3) {
        unsigned base=std::min(x,y);
        uint64_t small=(ha.mantissa*hb.mantissa)<<(x-base);
        uint64_t large=((hc.mantissa+1)*(hd.mantissa+1))<<(y-base);
        if(small>=large)return true;
    }
    mpz_mul(t,a,b);
    mpz_mul(u,c,d);
    return mpz_cmp(t,u)>=0;
}
struct Row {
    int count;
    vector<std::pair<int, int>> flips;
};
static void run(int n, bool cyclic) {
    check(3 <= n && n <= 16, "allowed sizes are 3 through 16");
    int bound = 1 << n;
    vector<int> orbit(bound,-1), size, rep;
    for (int x=1; x<bound; ++x) {
        if (!__builtin_parity(x) || orbit[x] >= 0) continue;
        int y=x, k=0;
        do {
            orbit[y] = (int) rep.size();
            ++k;
            if (cyclic) y=(y>>1) | ((y&1)<<(n-1));
        } while (y!=x);
        size.push_back(k);
        rep.push_back(x);
    }
    int m=(int) rep.size(), d=2*m;
    check(m<=1500, "orbit count exceeds resource limit");
    std::cout << "N=" << n << " orbits=" << m << " degree=" << d << std::flush;
    vector<Row> row(m);
    for(int i=0;i<m;++i) {
        int x=rep[i];
        row[i].count=__builtin_popcount(x);
        for(int k=0;k<n;++k){
            int y=x^(1<<((k+1)%n))^(1<<((k+2)%n));
            check(orbit[y]>=0, "pair flip changed parity");
            row[i].flips.push_back({orbit[y],(x>>k)&1});
        }
    }
    // H(y)=y^2 I+y V+W where y=N(1/alpha-2)/2 and H is scaled by N/4.
    // c(y) is monic. At the start of step j, A and B are coefficients
    // of y^(j-1), y^j in F(y), respectively. Enforce H F = c I.
    vector<Z> c(d+1), A(m*m), B(m*m), T(m*m);
    mpz_set_ui(c[d],1);
    Z left, right, trace;
    uint64_t comparisons=0;
    for(int j=d;j>=0;--j){
        mpz_set_ui(trace,0);
        for(int i=0;i<m;++i) {
            int k=row[i].count;
            for(int l=0;l<m;++l){
                int a=i*m+l;
                auto &u=T[a];
                mpz_mul_ui(u,A[a],2*k);
                mpz_addmul_ui(u,B[a],n*k);
                for(auto [r,b] : row[i].flips){
                    mpz_sub(u,u,A[r*m+l]);
                    if(b) mpz_submul_ui(u,B[r*m+l],n);
                }
                if(i==l) {
                    mpz_add(trace,trace,u);
                    mpz_addmul_ui(trace,B[a],n*k);
                    for (auto [r,b] : row[i].flips)
                        if (b) mpz_submul_ui(trace,B[r*m+l],n);
                }
            }
        }
        // The log derivative of the determinant suggests c_j. Only the
        // resulting polynomial identity and signs will be used.
        if(j<d) {
            check(mpz_divisible_ui_p(trace,d-j)!=0,"coefficient is not integral");
            mpz_divexact_ui(c[j],trace,d-j);
        }
        check(j<2 ? mpz_sgn(c[j].x)==0 : mpz_sgn(c[j].x)>0,"denominator");
        Head h0=head(c[j],left), h1=head(c[j>0?j-1:0],left);
        for(int i=0;i<m;++i) for(int l=0;l<m;++l) {
            int a=i*m+l;
            if(j<2) {
                check(mpz_sgn(T[a].x)==0,"polynomial identity");
            } else {
                if(i==l) mpz_sub(T[a],c[j],T[a]);
                else mpz_neg(T[a],T[a]);
                check(mpz_sgn(T[a].x)>=0,"negative numerator coefficient");
                if(l<i){
                    mpz_mul_ui(left,T[a],size[i]);
                    mpz_mul_ui(right,T[l*m+i],size[l]);
                    check(mpz_cmp(left,right)==0,"weighted symmetry");
                }
            }
            if(j<d && l<=i) {
                // F_{j-1} c_j >= F_j c_{j-1}. F_{-1} is zero.
                if(j>0) {
                    check(compare_products(A[a],c[j],B[a],c[j-1],h0,h1,left,right),
                          "coefficient ratio");
                    ++comparisons;
                }
            }
        }
        B.swap(A); A.swap(T);
    }
    std::cout << " adjacent=" << comparisons << " PASS\n" << std::flush;
}
int main(int argc,char** argv) {
    for(int i=1;i<argc;++i) {int n=std::stoi(argv[i]);run(std::abs(n),n>0);}
}
