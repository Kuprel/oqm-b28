// Candidate generator for cut fields. All output needs independent validation.
#include <cmath>
#include <cstdint>
#include <algorithm>
using namespace std;
using I=__int128_t;
constexpr int tile=512;
using U=uint64_t;
constexpr double unit = 0x1p112;
extern "C" void diagonal(int n,double t,double* out) {
  int d=1<<n;
  for(int x=0;x<d;x++)
    out[x]=1+(n+1)*t*t + 4*(1+t)*__builtin_popcount(x%(d/2))-2*t*(1-2*(x>>(n-1)));
}
extern "C" void square(int n,double t,const double* __restrict a,const double* __restrict diag,double* __restrict out) {
  int d=1<<n,k=min(d,tile);
  for(int l=0;l<d;l+=k) {
    for(int x=l;x<l+k;x++) out[x]=diag[x]*a[x];
    for(int i=0;i<n;i++) {
      int mask=(3<<i)&(d-1),m= (1<<i)>>1;
      if(m>=k) {
        double s=-2*t-((l&m)?4:0);
        auto b=a+(l^mask);
        for(int h=0;h<k;h++) out[l+h]+=s*b[h];
      } else {
        for(int x=l;x<l+k;x++) out[x]+=(-2*t-((x&m)?4:0))*a[x^mask];
      }
    }
  }
}

template<class T> void apply_cut(int n,const T* __restrict a, T* __restrict y,T* __restrict z) {
  int d=1<<n,k=min(d,tile);
  for(int l=0;l<d;l+=k) {
    for(int x=l;x<l+k;x++) { y[x]=a[x]; z[x]=-a[x]; }
    // Expand from the highest bit to the lowest. y is the linear direction.
    for(int i=n-1;i>=0;i--) {
      int f=1<<i, s=(f<<1)&(d-1);
      if(f>=k) {
        auto b=a+(l^f),c=a+(l^s);
        if (l&f) {
          for (int h=0;h<k;h++) {
            y[l+h]=b[h]-y[l+h]; z[l+h]=-z[l+h]-2*c[h];
          }
        } else {
          for (int h=0;h<k;h++) y[l+h]+=b[h];
        }
      } else {
        for(int x=l;x<l+k;x+=2*f) {
          for(int h=0;h<f;h++) {
            int p=x+h,r=p+f;
            y[p]+=a[r];y[r]=a[p]-y[r];
            z[r]=-z[r]-2*a[r^s];
          }
        }
      }
    }
  }
}
extern "C" void cut64(int n,const double* a,double* y,double* z){apply_cut(n,a,y,z);}
extern "C" void cut128(int n,const I* a,I* y,I* z){apply_cut(n,a,y,z);}
extern "C" int fixed(int d,const double* a,I* w,int add){
  for(int j=0;j<d;j++){
    if (!(abs(a[j])<64)) return -1;
    I x=(I)nearbyint(a[j]*unit);
    w[j]=add ? w[j]+x : x;
  }
  return 0;
}
extern "C" void as_double(int d,const I* w,double* y){
  for(int j=0;j<d;j++)y[j]=(double)w[j]/unit;
}
extern "C" int residual(int d, const I* G,const I* D,const I* p,double* y,I* largest) {
  I peak=0;
  const I lo=(U)(*p),hi=*p>>64,scale=(I)1<<96;
  const I limit=(I)1<<125;
  for (int j=0;j<d;j++){
    I v=G[j],z=D[j],a=(U)v,b=v>>64;
    using wide=__uint128_t;
    wide x=(wide)a * (wide)lo;
    I t=(x>>64);
    I w=t+a*hi+b*lo;
    I q=z+(w>>32)+(b*hi)*((I)1<<32);
    I r=(I)((U)x)+(I)(uint32_t)w*((I)1<<64);
    if (q<0 && r>0) { ++q; r-=scale; }
    y[j]=((double)q+(double)r/0x1p96)/unit;
    if (q>=((I)1<<29)||q<=-((I)1<<29)) peak=limit;
    else {
      I t=q*scale+r;
      peak=max(peak,t<0 ? -t:t);
    }
  }
  *largest=peak;
  return peak==limit;
}
extern "C" void norms(int n,double* u,double* v) {
  // Squared row norms of D(0) and D(1)
  int d=1<<n;
  for(int x=0;x<d;x++){
    int a=__builtin_popcount(x%(d/2));
    u[x]=1+4*a; v[x]=n+8*a+4*(x>>(n-1));
  }
}
extern "C" void minimum(int d,const I* G,const I* d0,const I* d1, I* m){
  I u=G[0];
  for(int j=0;j<d;j++)u=min(u,G[j]+d0[j]+min<I>(0,d1[j]));
  *m=u;
}
