// A finite monotonicity test for the odd sector on the periodic ring.
// c++ -O3 -std=c++17 -fno-fast-math boost.cpp -o boost
// A floating point iteration proposes positive test vectors. All
// inequalities on the vectors and secants are then checked on integers.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using std::vector;
using Z = __int128_t;
using I = int64_t;
using Id = uint32_t;
using Word = uint64_t;
static constexpr int D = 4000;
static constexpr I C = 1000000;
static constexpr int START = 516, FINISH = 696;  // .129 to .174
static void check(bool value, const char *message) {
    if (!value) throw std::runtime_error(message);
}

struct Bound {
    int x;
    I lo, hi;
};

// List all odd bit strings modulo cyclic rotation. For each representative
// store the N pair flips. The first k start one site after an occupied site.
struct Ring {
    int n;
    size_t m;
    vector<unsigned char> weight;
    vector<Id> edges;
    explicit Ring(int length) : n(length) {
        check(3 <= n && n <= 33, "size");
        const uint64_t end = uint64_t(1) << n;
        const Id empty = std::numeric_limits<Id>::max();
        vector<Id> lookup(end/2, empty);
        vector<Word> rep;
        for (uint64_t k=1; k<end; ++k) {
            const Word x=k;
            if (!__builtin_parityll(x) || lookup[x/2] != empty) continue;
            Word y=x;
            check(rep.size()<empty, "orbit index range");
            do {
                check(lookup[y/2] == empty, "duplicate rotation");
                lookup[y/2] = Id(rep.size());
                y=(y>>1) | ((y&1)<<(n-1));
            } while (y!=x);
            rep.push_back(x);
        }
        m=rep.size();
        check(m>0 && m<=(size_t(1)<<(n-1)), "size of orbit space");
        weight.resize(m);
        edges.resize(m*n);
        for (size_t i=0; i<m; ++i) {
            Word x=rep[i];
            int a=0, b=n;
            for (int j=0; j<n; ++j) {
                Word y=x^(Word(1)<<((j+1)%n))^(Word(1)<<((j+2)%n));
                Id t=lookup[y/2];
                check(t<m, "missing orbit");
                int loc=((x>>j)&1) ? a++ : --b;
                edges[n*i+loc]=t;
            }
            check(a==b && a==__builtin_popcountll(x), "weight partition");
            weight[i]=a;
        }
    }

    // A preconditioned iteration used solely to produce the candidates.
    int propose(int h, vector<double> &x) const {
        double t=double(h)/D;
        vector<double> older=x;
        double d[34]={}, scale[34]={};
        for (int k=1;k<=n;++k) {
            d[k]=4*(1+t)*k;
            scale[k]=0.95/(d[k]+n*t*t);
        }
        for (int step=1;step<=2000;++step) {
            double inertia=std::min(0.8,(h==520 ? 0.0 : 0.18)+.023*step);
            double hi=-1e99, lo=1e99, mu=0;
            bool report=step%2==0;
            for (size_t i=0;i<m;++i) {
                int k=weight[i];
                const Id *q=edges.data()+n*i;
                double a=0,b=0;
                for (int j=0;j<k;++j) a+=x[q[j]];
                for (int j=k;j<n;++j) b+=x[q[j]];
                double f=d[k]*x[i]-((4+2*t)*a+2*t*b);
                if (i==0) mu=std::clamp(f/x[i],-n*t*t,.05);
                if (report) {
                    double r=f/x[i];
                    hi=std::max(hi,r);
                    lo=std::min(lo,r);
                }
                older[i]=x[i]+inertia*(x[i]-older[i])-(1+inertia)*scale[k]*(f-mu*x[i]);
            }
            if (report && std::isfinite(hi) && lo<=hi && hi-lo<1.4e-07*n) return step;
            check(older[0]>0,"scale");
            double factor=1./older[0];
            for (double &val:older) val*=factor;
            older.swap(x);
        }
        throw std::runtime_error("no proposal");
    }

    // Check H-ne^2 I with e=h/D. The products D (H-ne^2 I) v
    // use only integers. Each row has at most 33 terms in either sum.
    Bound certify(int h, const vector<double> &x) const {
        check(h>=START && h<=850, "parameter range");
        vector<I> v(m);
        for (size_t i=0;i<m;++i) {
            check(x[i]>0 && x[i]<16, "proposal range");
            v[i]=std::llround(std::ldexp(x[i],48));
            check(v[i]>0 && v[i]<=(I(1)<<52), "weights");
        }
        Bound out{h, I(1)<<60, -(I(1)<<60)};
        for (size_t i=0; i<m; ++i) {
            const Id *p=edges.data()+i*n;
            I a=0,b=0;
            int k=weight[i];
            for (int j=0;j<k;++j) a+=v[p[j]];
            for (int j=k;j<n;++j) b+=v[p[j]];
            Z z=Z(4)*(D+h)*k*v[i]-Z(4*D+2*h)*a-Z(2*h)*b;
            Z r=z*C/v[i];
            check(-(Z(1)<<59) < r && r < (Z(1)<<59), "scaled quotient");
            // Truncation toward zero is within one unit in both directions.
            out.lo=std::min(out.lo,I(r)-1);
            out.hi=std::max(out.hi,I(r)+1);
        }
        return out;
    }
};

// Use past proposals only to initialize the next iteration. The
// subsequent bounds still require every row of a positive integer vector.
struct History {
    vector<int> nodes;
    vector<vector<double>> saved;
    void predict(int h, vector<double> &x) const {
        if (nodes.size()<2) return;
        size_t r=nodes.size();
        vector<double> coef(r,1.);
        for (size_t i=0; i<r; ++i) for (size_t j=0; j<r; ++j) if (j!=i)
            coef[i]*=double(h-nodes[j])/(nodes[i]-nodes[j]);
        for (size_t i=0; i<x.size(); ++i) {
            double z=0.;
            for (size_t j=0; j<r; ++j) z += coef[j]*saved[j][i];
            if (z>0. && z<16.) x[i]=z;
        }
    }
    void keep(int h, const vector<double> &x) {
        if (nodes.size()==4) {
            nodes.erase(nodes.begin());
            saved.erase(saved.begin());
        }
        nodes.push_back(h);
        saved.push_back(x);
    }
};

static void run(int n) {
    History history;
    Ring R(n);
    vector<double> v(R.m,1.);
    int a=START, step=4;
    int passes=0, iters=0;
    I margin=I(1)<<60;
    int b=a+step;
    std::cout<<"N="<<n<<" orbits="<<R.m<<"\n"<<std::flush;
    iters+=R.propose(b,v);
    Bound u=R.certify(b,v);
    history.keep(b,v);
    std::cerr << "start "<<b<<" steps "<<iters<<" spread "<<u.hi-u.lo<<"\n";
    for (;;) {
        static constexpr int steps[] = {5,5,5,6,6,7,7,8,9,10,11,12,13,15,17,20,23};
        step = passes < 17 ? steps[passes] : 24;
        int c=b+step;
        history.predict(c,v);
        int cost=R.propose(c,v);
        iters+=cost;
        history.keep(c,v);
        Bound w=R.certify(c,v);
        check(u.x==b && w.x==c && START<=a && a<b && b<c, "coverage");
        Z gap=Z(D)*(w.lo-u.hi)+Z(2)*a*n*(c-b)*C;
        if (gap<=0) std::cerr<<" failed interval "<<a<<" "<<b<<" "<<c<<" gap "<<double(gap)<<"\n";
        check(gap>0 && gap<(Z(1)<<60), "secant");
        margin=std::min(margin,I(gap));
        std::cout<<"cell "<<n<<" "<<a<<" "<<b<<" "<<c<<" "<<u.hi<<" "<<w.lo
                 <<" "<<I(gap)<<"\n"<<std::flush;
        std::cerr << "node "<<c<<" steps "<<cost<<" spread "<<w.hi-w.lo<<"\n";
        ++passes;
        if (b>=FINISH) break;
        a=b;
        b=c;
        u=w;
    }
    std::cout<<"N="<<n<<" intervals="<<passes<<" proposals="<<iters
             <<" min_gap="<<margin<<" PASS\n"<<std::flush;
}
int main(int argc,char **argv) {
    check(sizeof(size_t)>=8 && argc>=2, "provide the sizes to verify on a 64-bit CPU");
    std::cout<<"D="<<D<<" C="<<C<<" start="<<START<<" finish="<<FINISH<<"\n";
    for (int j=1;j<argc;++j) run(std::stoi(argv[j]));
}
