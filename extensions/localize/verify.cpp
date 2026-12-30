// Independent integer checks. The proposal program is not trusted.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <vector>

using i64=std::int64_t;
using Big=__int128;
using Vec=std::vector<i64>;
static constexpr i64 denom=10000000000000000LL;
static void require(bool ok,const char *reason) {
    if(!ok) throw std::runtime_error(reason);
}
static i64 take(){
    i64 x;
    require(std::fread(&x,sizeof(x),1,stdin)==1,"truncated input");
    return x;
}
static i64 narrow(Big v) {
    require(-(Big(1)<<62)<v && v<(Big(1)<<62),"value out of bounds");
    return i64(v);
}
static Big mag(Big v){return v<0?-v:v;}
static Big ceil_div(Big a,Big b){return a<=0?a/b:(a+b-1)/b;}
static void walsh(std::vector<Big> &v,int m){
    for(int h=1;h<m;h*=2)
        for(int i=0;i<m;i+=2*h)
            for(int k=i;k<i+h;++k) {
                Big a=v[k],b=v[k+h];
                v[k]=a+b;v[k+h]=a-b;
            }
}
// Reverse the prefix parities of x, including the current bit.
static unsigned index_of(unsigned x,int n){
    x^=x<<1; x^=x<<2; x^=x<<4; x^=x<<8; x^=x<<16;
    x=((x&0x55555555u)<<1)|((x>>1)&0x55555555u);
    x=((x&0x33333333u)<<2)|((x>>2)&0x33333333u);
    x=((x&0x0f0f0f0fu)<<4)|((x>>4)&0x0f0f0f0fu);
    x=__builtin_bswap32(x);
    return x>>(32-n);
}
static i64 sqrt_floor(Big x) {
    i64 a=0,b=1LL<<61;
    while(b-a>1){
        i64 c=(a+b)/2;
        if(Big(c)*c<=x) a=c;
        else b=c;
    }
    require(Big(a)*a<=x && x<Big(a+1)*(a+1),"inexact square root bound");
    return a;
}
static void verify_one(){
    i64 bits=take(),p=take();
    require(2<=bits && bits<=30,"size outside proof range");
    require(denom/5<=p && p<=denom,"invalid center");
    const int n=int(bits),m=1<<n;
    Vec w(m);
    Big norm=0;
    for(i64 &x:w){
        x=take();
        require(1<=x && x<=(i64(1)<<56),"invalid amplitude");
        norm+=Big(x)*x;
        require(norm<(Big(1)<<119),"excess total mass");
    }
    require(std::getc(stdin)==EOF && std::feof(stdin) && !std::ferror(stdin),"trailing data");
    // Each nonroot vertex is paired to its parent by toggling the
    // least occupied bit and the following bit, when present.
    std::vector<Big> work(m);
    for(int i=0;i<m;++i)work[i]=Big(w[i])*w[i];
    i64 load=0;
    for(int h=1;h<m;h*=2){
        int r=(2*h)&(m-1);
        for(int i=h;i<m;i+=2*h){
            int j=(i-h)^r;
            Big d=Big(w[i])*w[j];
            require(work[i]<=128*d,"excess load on a tree edge");
            load=std::max(load,narrow(ceil_div(work[i],d)));
            work[j]+=work[i];
        }
    }
    require(work[0]==norm,"tree did not collect the mass");
    // g=Gamma w, residual r_i=|denom (D(p/denom)w)_i|.
    // The auxiliary vector a may be changed freely. It is checked
    // via its exact Walsh transform before drawing any conclusion.
    Vec g(m),a(m),err(m);
    // The coarse radius also works with denom*err[i] as an upper
    // bound on r[i]. At the two largest sizes this saves 8 or 16 GiB.
    std::vector<Big> r(n<=28 ? m : 0);
    Big form=0,err2=0;
    for(int i=0;i<m;++i) {
        Big u=0,v=0,y=0;
        int sign=1,prev=0;
        for(int j=0;j<n;++j){
            int b=(i>>j)&1;
            i64 t=sign*w[i^(1<<j)];
            u+=t; v+=2*prev*t; y+=(2*b-1)*t;
            prev=b;
            if(b)sign=-sign;
        }
        u+=sign*w[i];v+=(2*prev-1)*sign*w[i];
        g[i]=narrow(u);a[i]=narrow(y);
        Big residual=mag(p*u+denom*v);
        if(n<=28) r[i]=residual;
        err[i]=narrow(ceil_div(residual,denom));
        require(err[i]<(i64(1)<<36),"large residual");
        err2+=Big(err[i])*err[i];
        form+=u*w[i];
        require(mag(form)<(Big(1)<<125),"large partial sum");
    }
    require(form>=norm,"insufficient slope in the proposed direction");
    // Every absolute entry in the row of D is <=3.
    for(int i=0;i<m;++i) {
        i64 row=err[i];
        for(int j=0;j<n;++j) row+=err[i^(1<<j)];
        require(Big(30000000)*row<=w[i],"excess row error for the square");
    }
    const i64 d=sqrt_floor(Big(1)<<(n+64));
    // Certify 2 Gamma w + (I-H) a > 0. Small coordinate corrections
    // are proposals only. Each new a is fully rechecked.
    for(int pass=0;pass<12;++pass) {
        for(int i=0;i<m;++i)work[i]=a[i];
        walsh(work,m);
        int corrected=0;
        Big radius=0;
        for(int i=0;i<m;++i){
            Big b=work[index_of(unsigned(i),n)];
            Big z=2*Big(g[i])+a[i]-ceil_div(b*(Big(1)<<32),b>=0?d:d+1);
            if(z*16<w[i]){
                a[i]=narrow(Big(a[i])+ceil_div(w[i],4)-z);
                ++corrected;
            }else{
                Big upper=n<=28 ? r[i] : Big(denom)*err[i];
                radius=std::max(radius,ceil_div(2*upper,z));
            }
        }
        if(corrected==0) {
            require(radius<denom/100000,"root localization too weak");
            i64 coarse=narrow(radius)+1;
            // Refine with the angle estimate after all other tests passed.
            Big by_norm=ceil_div(2*Big(denom)*(sqrt_floor(err2)+1),sqrt_floor(norm));
            i64 delta=narrow(std::min(by_norm,radius))+1;
            std::printf("bits %d load %lld pass %d center %lld coarse %lld radius %lld lower %lld upper %lld\n",
               n,(long long)load,pass,(long long)p,(long long)coarse,(long long)delta,(long long)(p-delta),(long long)(p+delta));
            std::fflush(stdout);
            return;
        }
    }
    throw std::runtime_error("no dual correction found");
}
int main(){
    try{
        static_assert(sizeof(unsigned)==4 && sizeof(i64)==8 && sizeof(Big)==16);
        verify_one();
    }catch(const std::exception &e){
        std::fprintf(stderr,"rejected: %s\n",e.what());
        return 1;
    }
}
