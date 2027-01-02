// Compute the minimum of both angle inequalities for every count pair.
// Angle weights are computed in Python. Scaled charges use 128 bits.
#include <algorithm>
#include <cstdint>

namespace {
using I = std::int64_t;
using Wide = __int128_t;
constexpr I N = 800;
}

extern "C" void step(const int* old, const int* other, int* result, const int* weights, bool left,
                     I t, I sw, I w, I shift, I width, I c, I d, I e, I f) {
    std::fill(result, result+N*N, 1000000000);
    for (I p=0; p<N; ++p) for (I s=0; s<N; ++s) {
        I center = 2*(p+s)+2, distance = left ? sw-center : center-sw;
        I z = w + (left ? 2*t-4*s-4 : 4*p-2*t) - std::max<I>(0,distance);
        I i=left?s:p, o=left?p:s;
        I u = 2*width - std::clamp<I>(distance-2-shift, 0, width);
        I v = width - std::clamp<I>(-distance-2-shift, 0, width);
        Wide amount = Wide(c) + Wide(d)*(i+o) + Wide(u)*u*(e+Wide(f)*i) + Wide(v)*v*(e+Wide(f)*o);
        int cost = 1 + int(amount >> 43);
        int lo = weights[std::clamp<I>(z, 0, 2*w)], hi = std::min(4096, weights[std::clamp<I>(z+4, 0, 2*w)]+1);
        const int* input=other+N*i;
        int val=old[N*p+s];
        for (I m=(p+s)/2; m<=(p+s+1)/2; ++m) {
            int* out=result+N*m;
            for (I k=0; k<N; ++k) {
                int x=input[k], a=val>=x?lo:hi;
                int b = (a*val+(4096-a)*x)/4096-cost;
                out[k]=std::min(b,out[k]);
            }
        }
    }
}
