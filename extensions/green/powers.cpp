// Exact coefficient check on odd periodic configurations, modulo rotation.
// For power-of-two lengths all the orbits have the same size.
// c++ -O3 -std=c++17 -fopenmp powers.cpp -lgmp -o powers
#include <chrono>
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
    check(cyclic && n <= 16 && (n & (n-1)) == 0, "this check requires a power of two");
    for (auto s : size) check(s==n, "all orbit lengths must equal N");
    auto start=std::chrono::steady_clock::now();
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
    // A coefficient of the inverse times a scalar polynomial is symmetric.
    // We form one triangle by the recurrence, then copy. At the two
    // lowest powers we verify the vanishing residual in both triangles.
    vector<Z> c(d+1), A(m*m), B(m*m), T(m*m);
    mpz_set_ui(c[d],1);
    Z left, right, trace;
    uint64_t comparisons=0;
    for(int j=d;j>=0;--j){
        mpz_set_ui(trace,0);
        // First propose the scalar coefficient from the diagonal.
        for(int i=0;i<m;++i) {
            int k=row[i].count, a=i*m+i;
            mpz_addmul_ui(trace,A[a],2*k);
            mpz_addmul_ui(trace,B[a],2*n*k);
            for(auto [r,b] : row[i].flips){
                mpz_sub(trace,trace,A[r*m+i]);
                if(b) mpz_submul_ui(trace,B[r*m+i],2*n);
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
        #pragma omp parallel reduction(+:comparisons)
        {
            Z p,q,u;
            #pragma omp for schedule(static,2)
            for(int i=0;i<m;++i) {
                int k=row[i].count;
                // Verify F_{j-2} = c_j I - V A - W B. The leading
                // identity at j=d holds with A=B=0. At j=0,1
                // F_{j-2} must be zero, entry by entry.
                for(int l=0;l<(j<2 ? m : i+1);++l) {
                    int a=i*m+l;
                    mpz_mul_ui(u,A[a],2*k);
                    mpz_addmul_ui(u,B[a],n*k);
                    for(auto [r,b] : row[i].flips){
                        mpz_sub(u,u,A[r*m+l]);
                        if(b) mpz_submul_ui(u,B[r*m+l],n);
                    }
                    if(j<2) {
                        check(mpz_sgn(u.x)==0,"polynomial identity");
                        mpz_set_ui(T[a],0);
                    } else {
                        if(i==l) mpz_sub(T[a],c[j],u);
                        else {
                            mpz_neg(T[a],u);
                            mpz_set(T[l*m+i],T[a]);
                        }
                        check(mpz_sgn(T[a].x)>=0,"negative numerator coefficient");
                    }
                    if(j<d && j>0 && l<=i) {
                        check(compare_products(A[a],c[j],B[a],c[j-1],h0,h1,p,q),
                              "coefficient ratio");
                        ++comparisons;
                    }
                }
            }
        }
        if(n>=16 && ((d-j)%32==0 || j==1)){
            double t=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
            std::cerr << "step " << d-j << '/' << d << " bits "
                      << mpz_sizeinbase(c[j].x,2) << " seconds " << t << '\n';
        }
        B.swap(A); A.swap(T);
    }
    check(comparisons==uint64_t(m)*(m+1)/2*(d-1), "wrong number of comparisons");
    std::cout << " adjacent=" << comparisons << " PASS\n" << std::flush;
}
int main(int argc,char** argv) {
    for(int i=1;i<argc;++i) {int n=std::stoi(argv[i]);run(std::abs(n),n>0);}
}
