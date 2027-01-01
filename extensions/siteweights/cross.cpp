// Exact coefficient checks in the two degree orders, n = 2,...,6.
// Requires the digit stream emitted by mdfull on the same machine.
#include <gmp.h>
#include <memory>
#define CROSS_ONLY
#include "mdfull.cpp"

struct Integer {
    mpz_t v;
    Integer(){mpz_init(v);}
    Integer(const Integer& z){mpz_init_set(v,z.v);}
    Integer(Integer&& z)noexcept{mpz_init(v);mpz_swap(v,z.v);}
    ~Integer(){mpz_clear(v);}
};
struct Totals {
    W pairs=0, negative_products=0, supported=0, strict=0, fails=0;
};
template<int N> struct Cross : Run<N> {
    using Base=Run<N>;
    using typename Base::Index;
    using Base::D;
    static constexpr int L=2*D;
    struct Term { Index a; Integer c; };
    using List=vector<Term>;
    U bin[2*D+N+1][N+1]={};
    int mode;
    explicit Cross(int m):mode(m){
        for(int n=0;n<=2*D+N;n++){
            bin[n][0]=1;
            for(int i=1;i<=min(n,N);i++){
                W t=W(bin[n-1][i-1])+bin[n-1][i];
                assert(t<=UINT32_MAX);
                bin[n][i]=U(t);
            }
        }
    }
    // The degree is fixed, so the first N coordinates determine the last.
    inline U place(const Index& a,const Index& b) const {
        U r=0,t=0;
        for(int i=0;i<N;i++){
            t+=a[i]+b[i]; r+=bin[t+i][i+1];
        }
        return r;
    }
    int degree(const Index& a,int left)const{
        return D-left+mode*(a[0]+a[N]);
    }
    static int sign(const int z[5]){
        for(int i=4;i>=0;i--){
            assert(-int(primes[i]/2)<=z[i] && z[i]<=int(primes[i]/2));
            if(z[i])return z[i]>0?1:-1;
        }
        return 0;
    }
    template<class F> void read(const char* path,F&& f){
        ifstream in(path,ios::binary);
        this->all(-1,[&](const Index& a,int left){
            int z[5];
            if(!in.read(reinterpret_cast<char*>(z),sizeof(z)))
                throw runtime_error("short or missing digit file");
            f(a,degree(a,left),z,sign(z));
        });
        if(in.peek()!=EOF || !in.eof())throw runtime_error("long digit file");
    }
    void check(const char* path,bool full){
        int top=-1,high=-1;
        U p[L+1]={},q[L+1]={};
        read(path,[&](const Index&,int r,const int*,int s){
            if(s<0){q[r]++;top=max(top,r);}
            if(s>0){p[r]++;high=max(high,r);}
        });
        assert(top>=0 && high>top && !p[0]);
        for(int r=0;r<=top;r++)assert(q[r]);
        vector<List> A(top+1),B(top+1);
        read(path,[&](const Index& a,int r,const int* z,int s){
            if(r>top || !s)return;
            List& list=s>0?A[r]:B[r];
            list.emplace_back();
            Term& f=list.back();
            f.a=a;
            for(int i=4;i>=0;i--){
                mpz_mul_ui(f.c.v,f.c.v,primes[i]);
                if(z[i]>=0)mpz_add_ui(f.c.v,f.c.v,z[i]);
                else mpz_sub_ui(f.c.v,f.c.v,-z[i]);
            }
            assert(mpz_sgn(f.c.v)==s);
            mpz_abs(f.c.v,f.c.v);
        });
        cout<<"n "<<N<<" order "<<mode<<" last_negative "<<top<<" last_positive "<<high<<"\n";
        Totals t;
        for(int r=1;r<=top;r++)for(int s=(full?0:r-1);s<r;s++){
            ++t.pairs;
            if(A[s].empty())continue;
            U len=bin[min(2*D,r+s)+N][N];
            auto work=make_unique<Integer[]>(len);
            vector<U> active;
            for(const Term& b:B[r])for(const Term& a:A[s]){
                U i=place(a.a,b.a);assert(i<len);
                if(!mpz_sgn(work[i].v))active.push_back(i);
                mpz_submul(work[i].v,a.c.v,b.c.v);
            }
            t.negative_products+=W(B[r].size())*A[s].size();
            t.supported+=active.size();
            for(const Term& b:B[s])for(const Term& a:A[r]){
                U i=place(a.a,b.a);assert(i<len);
                // Once positive, further additions cannot affect the sign.
                if(mpz_sgn(work[i].v)<=0)
                    mpz_addmul(work[i].v,a.c.v,b.c.v);
            }
            for(U i:active){
                int f=mpz_sgn(work[i].v);
                if(f<0){
                    if(t.fails<4)cout<<"failure "<<r<<" "<<s<<" index "<<i<<"\n";
                    t.fails++;
                }else if(f>0)t.strict++;
            }
            cerr<<"order "<<mode<<" pair "<<r<<" "<<s<<" elapsed "<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
        cout<<"pairs "<<t.pairs<<" negative_products "<<t.negative_products<<" tested "<<t.supported
            <<" strict "<<t.strict<<" failures "<<t.fails<<endl;
        if(t.fails)throw runtime_error("comparison failed");
    }
};
template<int N> void check(const char* path,bool full){
    for(int m=0;m<=1;m++)Cross<N>(m).check(path,full);
}
int main(int argc,char**argv){
    static_assert(sizeof(int)==4);
    if(argc!=3 && !(argc==4 && string(argv[3])=="all"))return 1;
    switch(atoi(argv[1])){
        case 2:check<2>(argv[2],argc==4);break;
        case 3:check<3>(argv[2],argc==4);break;
        case 4:check<4>(argv[2],argc==4);break;
        case 5:check<5>(argv[2],argc==4);break;
        case 6:check<6>(argv[2],argc==4);break;
        default:return 1;
    }
}
