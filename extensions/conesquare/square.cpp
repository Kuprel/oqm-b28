// Exact inverse charge test with one square retained. See ../coneweights/cone.cpp
// for the version without the rank-one term. Build with a C++17 compiler and GMP.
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
using Row = vector<std::pair<int,int>>;
struct Sector {
    int m;
    vector<int> weight;
    vector<Row> op;
    Sector(int n,bool cyclic) {
        check(3<=n && n<=16 && (cyclic || n<=12),"invalid size");
        const int d=1<<n;
        vector<int> idx(d,-1),rep;
        for(int x=1;x<d;++x) {
            if(!__builtin_parity(x) || idx[x]>=0)continue;
            int y=x,w=0;
            do {
                idx[y]=rep.size();++w;
                if(cyclic)y=(y>>1)|((y&1)<<(n-1));
            } while(y!=x);
            weight.push_back(w);
            rep.push_back(x);
        }
        m=rep.size();
        op.resize(m);
        // Check the row at every odd word, including nonrepresentatives.
        for(int x=1;x<d;++x) {
            if(!__builtin_parity(x))continue;
            int i=idx[x];
            check(i>=0 && i<m,"label");
            vector<int> row(m,0);
            for(int a=0;a<n;++a) {
                int y=x^(1<<a);
                int u=__builtin_parity(x&((1<<a)-1));
                for(int b=0;b<n;++b) {
                    if(!(y&(1<<((b+n-1)%n))))continue;
                    int v=__builtin_parity(y&((1<<b)-1));
                    int j=idx[y^(1<<b)];
                    check(j>=0,"parity");
                    row[j]+=u==v?1:-1;
                }
            }
            Row reduced;
            int sum=0;
            for(int j=0;j<m;++j)if(row[j]) {
                reduced.push_back({j,row[j]});sum+=row[j];
            }
            check(sum==0,"constant vector");
            if(rep[i]==x)op[i]=std::move(reduced);
            else check(rep[i]<x && reduced==op[i],"unequal rows in a class");
        }
    }
};
// S=DC+C^T D. Keep the diagonal and only the negative off-diagonal
// entries. A positive vector w with this matrix times w >= 0 proves PSD.
struct Compare {
    int m;
    uint64_t negatives=0;
    vector<Z> diag,sum,neg;
    vector<std::pair<int,int>> support;
    vector<unsigned long> w;
    Z a,b;
    explicit Compare(int n):m(n),diag(n),sum(n),neg(n*(n-1)/2),w(n) {}
    // The raw row test drops all positive off-diagonal terms. A negative
    // value of w^T Z w precludes every possible choice of positive weights.
    bool negativeForm() {
        mpz_set_ui(a,0);
        for(int i=0;i<m;++i) {
            mpz_mul_ui(b,diag[i],w[i]);
            mpz_sub(b,b,sum[i]);
            mpz_addmul_ui(a,b,w[i]);
        }
        return mpz_sgn(a.x)<0;
    }
    int test(const vector<int>& d,const vector<Z>& c,int pivot=-1) {
        vector<Z> v(m);
        if(pivot>=0) {
            check(pivot<m,"index");
            for(int i=0;i<m;++i) {
                mpz_mul_ui(v[i],c[i*m+pivot],d[i]);
                mpz_addmul_ui(v[i],c[pivot*m+i],d[pivot]);
                if(i!=pivot && mpz_sgn(v[i].x)>0)mpz_set_ui(v[i],0);
            }
            check(mpz_sgn(v[pivot].x)>0,"pivot");
        }
        // For e = S[pivot,pivot] > 0, apply the weighted test to e*S - vv^T.
        auto adjust=[&](Z& x,int i,int j) {
            if(pivot<0)return;
            mpz_mul(x,x,v[pivot]);
            mpz_submul(x,v[i],v[j]);
        };
        support.clear();
        for(int i=0;i<m;++i) {
            mpz_mul_ui(diag[i],c[i*m+i],2*d[i]);
            adjust(diag[i],i,i);
            check(mpz_sgn(diag[i].x)>=0,"negative diagonal");
            mpz_set_ui(sum[i],0);
            for(int j=0;j<i;++j) {
                mpz_mul_ui(a,c[i*m+j],d[i]);
                mpz_addmul_ui(a,c[j*m+i],d[j]);
                adjust(a,i,j);
                if(mpz_sgn(a.x)<0) {
                    mpz_neg(a,a);
                    mpz_add(sum[i],sum[i],a);
                    mpz_add(sum[j],sum[j],a);
                    mpz_set(neg[support.size()],a);
                    support.push_back({i,j});
                }
            }
        }
        negatives+=support.size();
        if(support.empty())return 0;
        const unsigned long unit=1000000;
        std::fill(w.begin(),w.end(),unit);
        const int budget=pivot<0 ? 60 : 512;
        for(int iter=1;iter<=budget;++iter) {
            bool ok=true;
            for(int i=0;i<m;++i) {
                if(iter==1)mpz_mul_ui(sum[i],sum[i],unit);
                mpz_mul_ui(b,diag[i],w[i]);
                if(mpz_cmp(b,sum[i])>=0)continue;
                if(!mpz_sgn(diag[i].x))return -1;
                mpz_cdiv_q(a,sum[i],diag[i]);
                if(mpz_sizeinbase(a,2)>31)return -1;
                w[i]=mpz_get_ui(a)+1;
                ok=false;
            }
            if(ok)return iter;
            for(int i=0;i<m;++i)mpz_set_ui(sum[i],0);
            size_t ix=0;
            for(auto [i,j]:support) {
                mpz_addmul_ui(sum[i],neg[ix],w[j]);
                mpz_addmul_ui(sum[j],neg[ix],w[i]);
                ++ix;
            }
        }
        return -2;
    }
};
static void run(int n,bool cyclic) {
    Sector s(n,cyclic);
    const int m=s.m;
    std::cout<<"N="<<n<<" cyclic="<<cyclic<<" dimension="<<m<<std::flush;
    vector<Z> c(m*m),t(m*m);
    Compare cmp(m);
    int signedCount=0,scaled=0,worst=0,fail=0,squares=0,excluded=0;
    Z p,r;
    mpz_set_ui(p,1);
    // c initially holds C_m = 0.  Form t = -A C_j, choose p_j by
    // the trace, then set C_{j-1} = t + p_j I.  Only this identity,
    // the comparison and the zero constant residual are required.
    for(int j=m;j>=0;--j) {
        mpz_set_ui(r,0);
        for(int i=0;i<m;++i) {
            for(int l=0;l<m;++l)mpz_set_ui(t[i*m+l],0);
            for(auto [k,v]:s.op[i]) {
                auto *dst=t.data()+i*m;
                auto *src=c.data()+k*m;
                if(v==1) for(int l=0;l<m;++l)mpz_sub(dst[l],dst[l],src[l]);
                else if(v==-1) for(int l=0;l<m;++l)mpz_add(dst[l],dst[l],src[l]);
                else if(v<0) for(int l=0;l<m;++l)mpz_addmul_ui(dst[l],src[l],-v);
                else for(int l=0;l<m;++l)mpz_submul_ui(dst[l],src[l],v);
            }
            mpz_sub(r,r,t[i*m+i]);
        }
        if(j<m) {
            check(mpz_divisible_ui_p(r,m-j),"division");
            mpz_divexact_ui(p,r,m-j);
        }
        if(j==0) {
            check(!mpz_sgn(p.x),"constant coefficient");
            for(auto &z:t)check(!mpz_sgn(z.x),"constant residual");
            break;
        }
        check(mpz_sgn(p.x)>0,"polynomial sign");
        for(int i=0;i<m;++i)mpz_add(t[i*m+i],t[i*m+i],p);
        c.swap(t);
        int it=cmp.test(s.weight,c);
        if(it==-2 && cyclic && n==15) {
            bool obstructed=cmp.negativeForm();
            if(obstructed)++excluded;
            int k=49;
            ++squares;
            std::cout<<" degree="<<j-1<<" obstruction="<<obstructed
                     <<" pivot="<<k<<std::flush;
            it=cmp.test(s.weight,c,k);
            std::cout<<" steps="<<it<<std::flush;
        } else if(cyclic && n>=11 && n<=14 && j==2) {
            // Exercise the same pivot at a smaller size even when the
            // unmodified row comparison already suffices.
            ++squares;
            it=cmp.test(s.weight,c,49);
        }
        if(it<0) {
            if(fail++<3)std::cout<<" failed-degree="<<j-1<<std::flush;
        }
        if(it!=0)++signedCount;
        if(it>1)++scaled;
        worst=std::max(it,worst);
    }
    std::cout<<" mixed="<<signedCount<<" pairs_examined="<<cmp.negatives
             <<" squares="<<squares<<" excluded="<<excluded
             <<" scaled="<<scaled<<" max_step="<<worst<<" failed="<<fail<<std::endl;
    check(fail==0,"comparison failure");
    if(cyclic && n==15)check(squares==4 && excluded>=1,"missing regression");
}
int main(int argc,char** argv) {
    for(int i=1;i<argc;++i) {
        int x=std::atoi(argv[i]);
        check(x>=-12 && x<=16,"size");
        run(std::abs(x),x>0);
    }
}
