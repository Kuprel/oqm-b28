// C++20. Determinant in independently varying squared fields.
// Fixed upper limits below are used in the coefficient-size and overflow proof.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
using namespace std;
using U=uint32_t;
using W=uint64_t;
constexpr U primes[5]={536870909,536870879,536870869,536870849,536870839};
bool prime(U p) {
    for (U i=2; i<=p/i; ++i) if (p%i==0) return false;
    return true;
}
template<U P> inline U inv(U a){
    // Extended Euclidean algorithm, coefficients reduced only at the end.
    assert(a && a<P);
    U x=P,y=a;
    int64_t u=0,v=1;
    while (y){
        U q=x/y; x-=q*y; swap(x,y); u-=q*v; swap(u,v);
    }
    assert(x==1);
    return u<0?u+P:u;
}
template<int N> struct Run {
    static_assert(N>=2 && N<=6);
    static constexpr int D=1<<(N-1), K=N+1;
    using Index=array<unsigned char,K>;
    using Vector=vector<U>;
    U choose[D+K+1][K+1]={};
    U len;
    array<Vector,5> crt;
    Run(){
        for (int n=0;n<=D+K;n++){
            choose[n][0]=1;
            for(int i=1;i<=min(n,K);i++)
                choose[n][i]=choose[n-1][i-1]+choose[n-1][i];
        }
        len=choose[D+K][K];
    }
    inline U rank(const Index& a)const{
        U r=0,t=0;
        for(int i=0;i<K;i++){
            t+=a[i]; r+=choose[t+i][i+1];
        }
        return r;
    }
    template<int L=K,class F> void list(int left,int omit,Index& a,F& f){
        if constexpr(L==0)f(a,left);
        else{
            int top=L-1==omit?0:left;
            for(int v=0;v<=top;v++){
                a[L-1]=v;
                list<L-1>(left-v,omit,a,f);
            }
        }
    }
    template<class F> void all(int omit,F&& f){
        Index a{};
        list(D,omit,a,f);
    }
    static int dest(int x,int j){return x^((1<<(j-1))%D);}
    static inline int sign(int x,int j){return 1-2*(popcount(U(x)%U(1<<(j-1)))%2);}
    template<U P> static U det(const Index& a){
        // Split on the first bit. Both off-diagonal blocks are a[0] I.
        // The other two blocks are H-T and -H-T, with T flipping the next bit.
        int h[D][N];
        alignas(64) W mat[D][D];
        for(int x=0;x<D;x++){
            h[x][0]=a[1];
            for(int j=2;j<=N;j++)
                h[x][j-1]=sign(x,j)*(a[j]+2*((x>>(j-2))&1)-(j==N));
            for(int y=0;y<D;y++)mat[x][y]=P;
            mat[x][x]+=a[0]*a[0];
        }
        for(int x=0;x<D;x++)for(int i=1;i<=N;i++){
            int z=dest(x,i);
            int c=h[x][i-1]+2*(i==1);
            for(int j=1;j<=N;j++)mat[x][dest(z,j)]+=c*h[z][j-1];
        }
        // Reduce only the pivot row and column. All additions fit in uint64_t.
        U ans=1;
        alignas(64) W b[D];
        for(int i=0;i<D;i++){
            U q=mat[i][i]%P;
            if(!q){
                int j=i+1;
                while(j<D && !(q=mat[j][i]%P))j++;
                if(j==D)return 0;
                for(int k=i;k<D;k++)swap(mat[i][k],mat[j][k]);
                ans=P-ans;
            }
            ans=W(ans)*q%P;
            if(i+1==D)break;
            const U c=inv<P>(q);
            for(int k=i+1;k<D;k++)b[k]=(mat[i][k]%P)*c%P;
            for(int j=i+1;j<D;j++){
                W t=P-mat[j][i]%P;
                if (t==P)continue;
                for(int k=i+1;k<D;k++)mat[j][k]+=t*b[k];
            }
        }
        return ans;
    }
    template<U P> void interp(Vector& X, int j, bool collect){
        U s[D+1],u[D+1][D+1];
        for(int i=0;i<=D;i++){
            s[i]=i*(i+2*(0<j&&j<N));
            for(int k=0;k<i;k++)u[i][k]=inv<P>(s[i]-s[k]);
        }
        all(j,[&](Index& a,int last){
            if(!last)return;
            U z[D+1],ids[D+1];
            for(int i=0;i<=last;i++){a[j]=i; ids[i]=rank(a);z[i]=X[ids[i]];}
            if(!collect){
                for(int t=1;t<=last;t++)for(int i=last;i>=t;i--)
                    z[i]=W(z[i]+P-z[i-1])*u[i][i-t]%P;
            }else{
                for(int t=last-1;t>=0;t--)for(int i=t;i<last;i++)
                    z[i]=(z[i]+W(P-s[t])*z[i+1])%P;
            }
            for(int i=0;i<=last;i++)X[ids[i]]=z[i];
            a[j]=0;
        });
    }
    template<int J> void residue(){
        constexpr U P=primes[J];
        static_assert(P<(1U<<29));
        U ctr=0;
        Vector& X=crt[J];
        X.resize(len);
        all(-1,[&](Index& a,int){
            X[rank(a)]=det<P>(a);
            ++ctr;
            if(ctr%1000000==0)cerr<<"evaluated "<<J<<' '<<ctr<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
        });
        cerr<<"eval done "<<J<<" count "<<ctr<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
        assert(ctr==len);
        for(int op=0;op<2;op++)for(int j=0;j<K;j++)interp<P>(X,j,op);
        cerr<<"recovered "<<J<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
        if constexpr (J+1<5)residue<J+1>();
    }
    void check(bool dump,const char* file){
        ofstream sink;
        if(file)sink.open(file,ios::binary|ios::trunc);
        if(file&&!sink)throw runtime_error("opening digit stream");
        residue<0>();
        U invs[5][5];
        for(int j=0;j<5;j++){
            W z=1;
            for(int i=0;i<j;i++){
                W p=primes[j],t=primes[i]%p;
                for(U k=p-2;k;k>>=1,t=t*t%p) if(k&1)z=z*t%p;
                invs[i][j]=z;z=1;
            }
        }
        vector<signed char> sign(len);
        U pos[D+1]={},neg[D+1]={},zero=0;
        all(-1,[&](Index& a,int left){
            U r=rank(a);int d=0;
            if(dump)for(int k=0;k<K;k++)cout<<int(a[k])<<' ';
            for(int j=0;j<5;j++){
                int p=primes[j],z=crt[j][r];assert(z>=0 && z<p);
                if(z>p/2)z-=p;
                if(file)sink.write(reinterpret_cast<const char*>(&z),sizeof(z));
                if(dump)cout<<z<<(j==4?'\n':' ');
                if(z)d=z>0?1:-1;
                for(int i=j+1;i<5;i++)
                    crt[i][r]=W(int(crt[i][r])+int(primes[i])-z)*invs[j][i]%primes[i];
            }
            sign[r]=d;
            if(d>0)pos[D-left]++;
            else if(d<0)neg[D-left]++;
            else zero++;
        });
        if(file){sink.close();if(!sink)throw runtime_error("writing digit stream");}
        if(dump)return;
        cout<<"n "<<N<<" terms "<<len<<" zero "<<zero<<"\n";
        U minus=0,plus=0;
        for(int t=0;t<=D;t++){
            minus+=neg[t];plus+=pos[t];
            cout<<"degree "<<t<<" pos "<<pos[t]<<" neg "<<neg[t]<<"\n";
        }
        assert(plus+minus+zero==len);
        cout<<"n "<<N<<" total negative "<<minus<<" positive "<<plus<<"\n";
        for(int j=0;j<K;j++){
            U failures=0,rows=0;
            all(j,[&](Index& a,int last){
                bool seen=false;
                ++rows;
                for(int i=0;i<=last;i++){
                    a[j]=i;int d=sign[rank(a)];
                    if(d>0)seen=true;
                    if(seen && d<0){
                        failures++;
                        if(failures<=3){
                            cout<<"failure axis "<<j<<" exponent";
                            for (int k=0;k<K;k++)cout<<' '<<int(a[k]);
                            cout<<"\n";
                        }
                        break;
                    }
                }
                a[j]=0;
            });
            assert(rows==choose[D+K-1][K-1]);
            cout<<"axis "<<j<<" rows "<<rows<<" descents "<<failures<<endl;
        }
        cerr<<"finished "<<N<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
#ifndef CROSS_ONLY
int main(int argc,char**argv){
    for(U p:primes)assert(prime(p));
    for(int i=1;i<5;i++)assert(primes[i]<primes[i-1]);
    static_assert(sizeof(int)==4);
    if(argc<2 || argc>3)return 1;
    bool dump=argc==3&&string(argv[2])=="--dump";
    const char* file=argc==3&&!dump?argv[2]:nullptr;
    switch(atoi(argv[1])){
        case 2:Run<2>().check(dump,file);break;
        case 3:Run<3>().check(dump,file);break;
        case 4:Run<4>().check(dump,file);break;
        case 5:Run<5>().check(dump,file);break;
        case 6:Run<6>().check(dump,file);break;
        default:return 1;
    }
}
#endif
