// Floating-point proposals only. The integer verifier is a separate program.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
#include <chrono>
using Vec=std::vector<double>;
using Stamp=std::chrono::steady_clock;
struct Ground {
    const int n, dim, mask;
    int calls=0;
    Vec w, r, p, y;
    double table[2][32];
    explicit Ground(int n): n(n), dim(1<<n), mask(dim-1),w(dim),r(dim),p(dim),y(dim) {
        w[0]=1;
    }
    void set(double t) {
        // H = D^2. Delete the vacuum row and solve with w[vacuum] fixed at 1.
        double c=1+(n+1)*t*t-2*t;
        for(int b=0;b<2;++b)
            for(int k=0;k<n;++k)
                table[b][k]=c+4*(1+t)*k+4*t*b;
    }
    inline double diagonal(int i) const {
        return table[i>>(n-1)][__builtin_popcount(i&(mask>>1))];
    }
    void square(double t, const double* __restrict v,double* __restrict out) {
        ++calls;
        const int d=dim;
        // Each output tile is completed in cache. The high-bit
        // neighbors connect it to contiguous stripes in other tiles.
        const int block=std::min(d,1<<11);
        const int start=__builtin_ctz(block);
        for(int l=0;l<d;l+=block){
            for(int i=l;i<l+block;++i) out[i]=diagonal(i)*v[i];
            for(int j=0;j<start-1;++j)edges(t,j,l,l+block,v,out);
            for(int j=std::max(0,start-1);j<n;++j) {
                int flip=(3u<<j)&unsigned(mask);
                int part=j ? 1<<(j-1) : 1;
                int span=std::min(part,block);
                for(int u=l;u<l+block;u+=span){
                    int a=u^flip;
                    double coeff=2*t+(j && (u&part) ? 4 : 0);
                    for(int k=0;k<span;++k)out[u+k]-=coeff*v[a+k];
                }
            }
        }
        out[0]=0;
    }
    inline void edges(double t,int j,int lo,int hi,const double* __restrict v,double* __restrict out) const {
        int h=1<<j, b=(2*h)&mask;
        double c=2*t, e=4+c;
        if(j==0){
            for(int i=lo;i<hi;i+=2){
                int a=(i^b)+h;
                out[i]-=c*v[a];out[a]-=c*v[i];
            }
        }else{
            for(int i=lo;i<hi;i+=2*h){
                int a=(i^b)+h;
                for(int k=0;k<h/2;++k){
                    out[i+k]-=c*v[a+k];out[a+k]-=c*v[i+k];
                }
                for(int k=h/2;k<h;++k){
                    out[i+k]-=e*v[a+k];out[a+k]-=e*v[i+k];
                }
            }
        }
    }
    double solve(double t, double tolerance) {
        set(t);
        square(t,w.data(),r.data());
        double error=0;
        for(int i=0;i<dim;++i){
            r[i]=-r[i];p[i]=r[i]/diagonal(i);error+=p[i]*r[i];
        }
        for(int it=0;it<1600 && error>tolerance*tolerance;++it) {
            square(t,p.data(),y.data());
            double dot=0;
            for(int i=0;i<dim;++i)dot+=p[i]*y[i];
            double a=error/dot;
            double next=0;
            for(int i=0;i<dim;++i){
                w[i]+=a*p[i];
                r[i]-=a*y[i];
                next+=r[i]*r[i]/diagonal(i);
            }
            double b=next/error;
            for(int i=0;i<dim;++i)p[i]=r[i]/diagonal(i)+b*p[i];
            error=next;
        }
        return error;
    }
    // Rayleigh quotient correction for the signed charge
    double correction(double t){
        long double num=0, den=0;
        for(int i=0;i<dim;++i){
            double z=1,a=0,b=0;
            for(int j=0;j<n;++j){
                double l=z*w[i^(1<<j)];
                b+=l;a+=(t+2*(j ? (i>>(j-1))&1 : 0))*l;
                if((i>>j)&1) z=-z;
            }
            b+=z*w[i];a+=(t-1+2*(i>>(n-1)))*z*w[i];
            num+=a*w[i];den+=b*w[i];
        }
        return (double)(-num/den);
    }
    void propose(double t, int nsteps) {
        auto t0=Stamp::now();
        for (int k=0;k<nsteps;k++){
            double tol=k==0 ? 1.e-4 : k==1 ? 1.e-7 : k==2 ? 1.e-12 : 1.e-16;
            solve(t,tol);
            double inc=correction(t);
            double seconds=std::chrono::duration<double>(Stamp::now()-t0).count();
            std::fprintf(stderr,"n %d iter %d t %.16f delta %+.5e calls %d (%.2f s)\n",n,k,t,inc,calls,seconds);
            if(!std::isfinite(inc) || std::abs(inc)>.125)
                throw std::runtime_error("choose a starting parameter closer to the crossing");
            if(k+1<nsteps)t+=inc;
        }
        constexpr int scale=56;
        auto write=[](long long i){ if(std::fwrite(&i,sizeof(i),1,stdout)!=1)throw std::runtime_error("output error"); };
        write(n);write(std::llround(1.e16*t));
        for(double v:w) {
            if(!(v>0&&v<1.1))throw std::runtime_error("invalid amplitude");
            write(std::llround(std::ldexp(v,scale)));
        }
    }
};
int main(int argc,char**argv) {
    try{
        if(argc<3||argc>4)throw std::invalid_argument("usage: proposal n start [iterations]");
        int n=std::atoi(argv[1]);
        if(n<2||n>30)throw std::invalid_argument("choose 2 to 30 bits");
        Ground g(n);
        g.propose(std::atof(argv[2]),argc>3?std::atoi(argv[3]):6);
    }catch(const std::exception&e){std::fprintf(stderr,"proposal failed: %s\n",e.what());return 1;}
}
