// Exact positive-root test for det D_n(e). See README for the argument.
// Coefficients are stored in increasing order, starting with the constant.
#include <gmp.h>
#include <omp.h>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Row = std::vector<int32_t>;
using I = int64_t;
using U = uint64_t;
static void require(bool b, const char* s) {
    if (!b) throw std::runtime_error(s);
}
static bool prime(int p) {
    if (p<2) return false;
    for (int j=2; j*j<=p; ++j) if (p%j==0) return false;
    return true;
}
struct Field {
    int p;
    U reciprocal;
    explicit Field(int x) : p(x), reciprocal(UINT64_MAX/x) {}
    // p is odd, so reciprocal is floor(2^64/p). The estimated quotient
    // cannot exceed the true one and is short by at most one.
    int reduce(U x) const {
        U q=(static_cast<unsigned __int128>(x)*reciprocal)>>64;
        U r=x-q*p;
        return int(r>=U(p) ? r-p : r);
    }
    int neg(U x) const {
        int r=reduce(x);
        return r ? p-r : 0;
    }
    int inv(int a) const {
        int b=1;
        for (int j=p-2;j>0;j/=2) {
            if (j%2) b=reduce(U(b)*a);
            a=reduce(U(a)*a);
        }
        return b;
    }
};

// With the outermost bit last, D_0(0) = [-1], C_0 = [1].
// At each doubling, D has diagonal blocks D and -D-2X, with X
// exchanging the halves (identity at size one). C has blocks C,I,I,-C.
// Parity supplies the minus sign on every enclosing lower block.
static int sign(int i) {return 1-2*__builtin_parity(unsigned(i));}
static void zero_charge(const Row& v, Row& z) {
    int d=int(v.size());
    for (int j=0;j<d;++j) z[j]=-sign(j)*v[j];
    for (int h=1;h<d;h*=2) {
        for (int j=h;j<d;j+=2*h) {
            int s=-2*sign(j/(2*h));
            if (h==1) z[j]+=s*v[j];
            else {
                int m=h/2;
                for (int k=0;k<m;++k) {
                    z[j+k]+=s*v[j+m+k];
                    z[j+m+k]+=s*v[j+k];
                }
            }
        }
    }
}
static void linear_part(const Row& v, Row& z) {
    int d=int(v.size());
    for (int j=0;j<d;++j) z[j]=sign(j)*v[j];
    for (int h=1;h<d;h*=2) {
        for (int j=0;j<d;j+=2*h) {
            int s=sign(j/(2*h));
            for (int k=0;k<h;++k) {
                z[j+k]+=s*v[j+h+k];
                z[j+h+k]+=s*v[j+k];
            }
        }
    }
}
static I dot(const Row& x,const Row& y) {
    I z=0;
    for (size_t i=0;i<x.size();++i) z+=I(x[i])*y[i];
    return z;
}

// F is the normalized character transform with phase
// sum_{i+j>=n-1} x_i y_j, i,j bit numbers increasing from the right.
// It commutes with D and C and has trace zero. We use the F=+1
// subspace. The initial vector is 2^(n/2) times (I+F)e_0.
// For k>0 use h_k=-(n+1) v_k^T D v_{k-1}, by orthogonality.
static bool compute(int n,const Field& F,Row& result) {
    const int full=1<<n;
    const int d=full/2;
    const int p=F.p;
    const int offset=(n+1)*(2*n+1)*p;
    Row u(full),v(full,1),z(full),zprev(full),cd(full),a(d+1),b(d+1);
    a[0]=1;
    v[0]+=1<<(n/2);
    linear_part(v,zprev);
    int prev=1;
    for (int k=0;k<d;++k) {
        int norm=int(dot(v,zprev)%p);
        if (k) norm=F.neg(U(n+1)*(norm+p));
        if (!norm) return false;
        zero_charge(v,z);
        linear_part(z,cd);
        I c=dot(v,z)%p;
        int alpha=F.neg(U((n+1)*(c+p))*F.inv(norm));
        int beta=F.reduce(U(norm)*F.inv(prev));
        prev=norm;
        for (int j=0;j<full;++j)
            u[j]=F.neg(U(I(cd[j])+offset)+U(alpha)*v[j]+U(beta)*u[j]);
        v.swap(u);zprev.swap(z);
        for (int j=0;j<=k;++j)
            b[j]=F.neg(U(p-(j ? a[j-1] : 0))+U(alpha)*a[j]+U(beta)*b[j]);
        b[k+1]=1;
        a.swap(b);
    }
    require(v==Row(full),"final vector did not vanish");
    result.swap(a);
    return true;
}

static void solve(int n,bool dump) {
    require(2<=n && n<=16 && n%2==0,"expected even n from 2 to 16");
    const int d=1<<(n-1);
    int p=1<<22;
    // Upper bounds for the unreduced tensor contractions, the offset,
    // and both signed scalar products in compute.
    while (I(n+1)*(2*n+1)*p>INT32_MAX ||
           U(p)*p>U(INT64_MAX)/(2*n+1)/d/2) p/=2;
    mpz_t mod,target,check;
    mpz_inits(mod,target,check,nullptr);
    mpz_set_ui(mod,1);
    // q(t) = (n+1)^(-d/2) det((n+1)t I + C D) = +/-det(D+t C).
    // On |t|=1 the restricted mean squared row norm is at most 2*(5n-2).
    // Hadamard, AM-GM and the coefficient formula bound every integer.
    mpz_ui_pow_ui(target,2*(5*n-2),d/2);
    mpz_mul_2exp(target,target,1);
    mpz_t* coeff=new mpz_t[d+1];
    for (int j=0;j<=d;++j) mpz_init(coeff[j]);
    int good=0,skipped=0;
    const int workers=omp_get_max_threads();
    require(workers>0 && workers<=128,"invalid thread count");
    std::vector<int> m(workers);
    std::vector<Row> result(workers);
    std::vector<int> ok(workers);
    --p;
    while (mpz_cmp(mod,target)<=0) {
        for (int k=0;k<workers;k++) {
            while (!prime(p)) {
                require(p>2,"ran out of moduli");
                p-=2;
            }
            m[k]=p;
            p-=2;
        }
        #pragma omp parallel for schedule(static)
        for (int k=0;k<workers;k++) {
            Field F(m[k]);
            ok[k]=(m[k]>(1<<(n/2))+1 && compute(n,F,result[k]));
        }
        for (int k=0;k<workers;k++) {
            if (!ok[k]) {++skipped;continue;}
            const int l=m[k];
            const Field F(l);
            const int inverse=F.inv(int(mpz_fdiv_ui(mod,l)));
            int scale=1;
            for (int j=0;j<n-1;j++) {
                if (j==0) scale=F.inv(n+1);
                else scale=F.reduce(U(scale)*scale);
            }
            for (int j=0;j<=d;j++) {
                int r=int(mpz_fdiv_ui(coeff[j],l));
                int v=F.reduce(U(scale)*result[k][j]);
                int c=F.reduce(U(v+l-r)*inverse);
                mpz_addmul_ui(coeff[j],mod,c);
                scale=F.reduce(U(scale)*(n+1));
            }
            mpz_mul_ui(mod,mod,l);
            ++good;
            if (!(good%64) || good==1) {
                std::cerr<<"n="<<n<<" moduli="<<good<<" bits="<<mpz_sizeinbase(mod,2)
                         <<"/"<<mpz_sizeinbase(target,2)<<"\n";
            }
        }
    }
    int prev=0,count=0,change=-1,zeros=0;
    for (int j=0;j<=d;++j) {
        mpz_mul_2exp(check,coeff[j],1);
        if (mpz_cmp(check,mod)>0) mpz_sub(coeff[j],coeff[j],mod);
        mpz_mul_2exp(check,coeff[j],1);
        require(mpz_cmpabs(check,target)<=0,"bad coefficient");
        int signum=mpz_sgn(coeff[j]);
        if (signum) {
            if (prev && signum!=prev) {++count;change=j;}
            prev=signum;
        } else ++zeros;
        if (dump) gmp_printf("%Zd\n",coeff[j]);
    }
    std::cerr<<"n="<<n<<" d="<<d<<" moduli="<<good<<" skipped="<<skipped
             <<" changes="<<count<<" last="<<change<<" zeros="<<zeros<<"\n";
    mpz_ui_pow_ui(check,n+1,d/2);
    require(mpz_cmp(coeff[d],check)==0 && mpz_sgn(coeff[0])<0 &&
            count==1,"inconclusive positive-root test");
    for (int j=0;j<=d;++j) mpz_clear(coeff[j]);
    delete[] coeff;
    mpz_clears(mod,target,check,nullptr);
}
int main(int argc,char**argv) try {
    require(argc>=2,"pass sizes");
    for (int j=1;j<argc;++j) {
        std::string s(argv[j]);
        size_t end;
        int n=std::stoi(s,&end);
        require(end==s.size(),"invalid size");
        solve(n,true);
    }
} catch (const std::exception& e) {
    std::cerr<<"Rejected: "<<e.what()<<"\n";
    return 1;
}
