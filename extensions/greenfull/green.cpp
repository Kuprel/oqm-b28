// Polynomial certificates for the inverse of the squared charge. Requires GMP.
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
static void check(bool ok,const char *msg) {
    if(!ok) throw std::runtime_error(msg);
}

// Extract a lower and an upper bound with a common power-of-two scale.
// Both comparisons are exact. When the intervals overlap, multiply in full.
struct Leading {
    uint64_t a;
    long e;
    explicit Leading(const Z& x) {
        static_assert(GMP_NUMB_BITS==64 && GMP_NAIL_BITS==0);
        long d=mpz_size(x);
        if(!d) { a=0; e=0; return; }
        auto t=mpz_getlimbn(x,d-1);
        int s=__builtin_clzll(t);
        uint64_t b=t<<s;
        if(s && d>=2)b|=mpz_getlimbn(x,d-2)>>(64-s);
        a=b>>2;
        e=d*64-s-62;
    }
};
// For a nonzero argument a*2^e <= x < (a+1)*2^e, 2^61 <= a < 2^62.
static int compareProducts(Leading a,Leading b,Leading c,Leading d) {
    if(!a.a||!b.a)return c.a&&d.a ? -1 : 0;
    if(!c.a||!d.a)return 1;
    long delta=a.e+b.e-c.e-d.e;
    if(delta>1)return 1;
    if(delta< -1)return -1;
    using W=unsigned __int128;
    int l=delta>0,r=delta<0;
    if(((W(a.a)*b.a)<<l)>=((W(c.a+1)*(d.a+1))<<r))return 1;
    if(((W(a.a+1)*(b.a+1))<<l)<=((W(c.a)*d.a)<<r))return -1;
    return 0;
}
struct Edge {
    int k, v, z;
    bool operator==(const Edge& x) const {
        return k==x.k && v==x.v && z==x.z;
    }
};
struct Sector {
    vector<int> rep;
    vector<vector<Edge>> op;
    Sector(int n,bool cyclic) {
        const int d=1<<n;
        vector<int> idx(d,-1);
        for(int x=1;x<d;++x) {
            if(!__builtin_parity(x)||idx[x]>=0)continue;
            int y=x;
            do {
                idx[y]=rep.size();
                if(cyclic)y=(y>>1)|((y&1)<<(n-1));
            } while(y!=x);
            rep.push_back(x);
        }
        int m=rep.size();op.resize(m);
        // Form the rows of -V and -Z at every odd configuration.
        for(int x=1;x<d;++x) {
            if(!__builtin_parity(x))continue;
            int i=idx[x];
            check(i>=0&&i<m,"label");
            vector<int> v(m),z(m);
            for(int j=0;j<n;++j) {
                int y=x^(1<<((j+1)%n))^(1<<((j+2)%n));
                int k=idx[y];
                check(k>=0 && k<m,"toggle");
                v[k]++;
                if((x>>j)&1) {
                    v[i]-=2;
                    z[k]+=n;
                    z[i]-=n;
                }
            }
            vector<Edge> row;
            for(int j=0;j<m;++j)
                if(v[j]||z[j])row.push_back({j,v[j],z[j]});
            if(rep[i]==x)op[i]=std::move(row);
            else check(rep[i]<x && op[i]==row,"inequality of rows in a class");
        }
    }
};
static void combine(Z& r,const Z& x,int a) {
    if(a==1)mpz_add(r,r,x);
    else if(a==-1)mpz_sub(r,r,x);
    else if(a>0)mpz_addmul_ui(r,x,a);
    else if(a<0)mpz_submul_ui(r,x,-a);
}
static void run(int n,bool cyclic) {
    Sector s(n,cyclic);
    const int m=s.rep.size(),top=2*m;
    std::cout<<"N="<<n<<" cyclic="<<cyclic<<" dimension="<<m<<std::flush;
    vector<Z> a(m*m),b(m*m),c(m*m),d(top+1);
    Z h,left,right;
    uint64_t pairs=0,ties=0,nonzero=0;
    // Descending recurrence for U[i-2] with a=U[i-1], b=U[i].
    for(int i=top;i>=0;--i) {
        mpz_set_ui(h,0);
        for(int j=0;j<m;++j)for(auto e:s.op[j]) {
            combine(h,a[e.k*m+j],-e.v);
            combine(h,b[e.k*m+j],-2*e.z);
        }
        // The trace only proposes a scalar coefficient.
        if(i==top)mpz_set_ui(d[i],1);
        else {
            check(mpz_divisible_ui_p(h,top-i),"inexact division");
            mpz_divexact_ui(d[i],h,top-i);
        }
        if(i<2)check(!mpz_sgn(d[i].x),"low denominator");
        else check(mpz_sgn(d[i].x)>0,"denominator sign");
        // At this point b=U[i] and c=U[i+1] from previous iterations.
        // The denominator has zero constant and linear coefficients.
        if(i>=2 && i<top-2) {
            Leading x(d[i+1]),y(d[i]);
            for(int j=0;j<m*m;++j) {
                ++pairs;
                if(!mpz_sgn(b[j].x) && !mpz_sgn(c[j].x)) { ++ties;continue; }
                int k=compareProducts(x,Leading(b[j]),y,Leading(c[j]));
                if(!k) {
                    mpz_mul(left,d[i+1],b[j]);
                    mpz_mul(right,d[i],c[j]);
                    k=mpz_cmp(left,right);
                }
                if(k<0)std::cout<<" step="<<i<<" x="<<s.rep[j/m]<<" y="<<s.rep[j%m]<<std::endl;
                check(k>=0,"ratio inversion");
                if(!k)++ties;
            }
        }
        for(int j=0;j<m;++j) {
            auto *dst=c.data()+j*m;
            for(int l=0;l<m;++l)mpz_set_ui(dst[l],0);
            for(auto e:s.op[j]) {
                auto *p=a.data()+e.k*m;auto *q=b.data()+e.k*m;
                if(e.v)for(int l=0;l<m;++l)combine(dst[l],p[l],e.v);
                if(e.z) {
                    for(int l=0;l<m;++l)combine(dst[l],q[l],e.z);
                }
            }
        }
        for(int j=0;j<m;++j)mpz_add(c[j*m+j],c[j*m+j],d[i]);
        for(const auto &z:c) {
            int sign=mpz_sgn(z.x);
            if(i<2)check(!sign,"nonzero low residual");
            else check(sign>=0,"numerator sign");
            if(sign)++nonzero;
        }
        b.swap(a);a.swap(c);
    }
    std::cout<<" positive="<<nonzero<<" comparisons="<<pairs<<" strict="<<pairs-ties<<std::endl;
}
int main(int argc,char **argv) {
    for(int k=1;k<argc;++k) {
        int n=std::atoi(argv[k]);
        check((n>=3&&n<=16)||(n<=-3&&n>=-12),"size");
        run(std::abs(n),n>0);
    }
}
