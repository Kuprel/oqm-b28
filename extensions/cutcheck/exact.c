// Independent integer checks. The Lean proof reads its own inputs separately.
// Require little-endian signed two's complement __int128 and Clang _BitInt.
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__ || __SIZEOF_INT128__ != 16
#error "unsupported integer representation"
#endif

typedef __int128 word;
typedef _BitInt(384) wide;
typedef _BitInt(320) sum;
static const word scale = (word)1 << 96;
static const word unit = (word)1 << 112;

static sum magnitude(sum a) { return a < 0 ? -a : a; }

// Return zero on success. Positive return codes identify the failed test.
int verify_grid(int n, const word *data, int *location) {
    if (n < 2 || n > 26 || data[0] != n) return 1;
    int N = n + 1, dim = 1 << n;
    word p = data[1], h = data[2], m = data[3];
    if (p <= 0 || p > scale || h <= 0 || h > p || p+h > scale ||
        m <= 0 || m > unit) return 2;
    const word *w = data+4, *y = w+dim, *z = y+dim;
    if (w[0] <= 0 || z[0] != 0) return 3;
    for (int i = 0; i < dim; ++i) {
        *location = i;
        if (z[i] < 0 || z[i] > w[i] || w[i] > unit || z[i]*N >= m) return 4;
        // Absolute column sums of D_0 and G do not exceed 2N and N.
        if (y[i] < -((word)1<<119) || y[i] > ((word)1<<119)) return 5;
    }
    const wide radius = (wide)h*m;
    const wide threshold = (wide)18*N*N*h*scale*unit;
    const wide base = (wide)N*p*p + (wide)scale*scale - (wide)2*p*scale;
    const wide occupied = (wide)4*scale*(p+scale);
    for (int x = 0; x < dim; ++x) {
        *location = x;
        word gw = 0, dw = 0, gy = 0, dy = 0, zz = 0, oz = 0;
        int previous = 0, sign = 1;
        for (int i = 0; i < n; ++i) {
            int bit = 1 << i, j = x ^ bit;
            word a = sign*w[j], b = sign*y[j];
            gw += a;
            gy += b;
            dw += previous*a;
            dy += previous*b;
            word c = z[x ^ ((3 << i) & (dim-1))];
            zz += c;
            oz += previous*c;
            previous = (x & bit) ? 2 : 0;
            sign *= 1-previous;
        }
        gw += sign*w[x];
        gy += sign*y[x];
        dw += sign*(previous-1)*w[x];
        dy += sign*(previous-1)*y[x];
        if (gw+dy < m || gw+dy+gy < m) return 6;
        wide residual = (wide)p*gw + (wide)scale*dw;
        if (residual <= -radius || residual >= radius) return 7;
        if (x != 0) {
            // Expand the square first. Only adjacent double flips remain,
            // with the final double flip truncated to a single bit.
            int k = __builtin_popcount((unsigned)(x & ((dim >> 1)-1)));
            wide diag = base + k*occupied + (wide)2*previous*scale*p;
            wide gap = diag*z[x] - (wide)2*scale*((wide)p*zz + (wide)scale*oz);
            if (gap <= threshold) return 8;
        }
    }
    return 0;
}

int local_signs(int n, const word *data, int *out) {
    if (n < 2 || n > 26 || data[0] != n) return 1;
    int dim = 1 << n;
    const word *w = data+4, *z = w+2*dim;
    // Check independently before taking any products. At most 2^25
    // products per slice and a factor 10^9 in the final division.
    for (int i = 0; i < dim; ++i)
        if (z[i] < 0 || z[i] > w[i] || w[i] > unit) return 2;
    const int precision = 1000000000;
    int rows = 0, flips = precision, mass = precision;
    for (int j = 0; j < n; ++j) {
        int step = 1 << j;
        for (int base = 0; base < dim; base += 4*step) {
            sum score = 0, total = 0, error = 0, value = 0, absolute = 0, lost = 0;
            for (int i = 0; i < step; ++i) {
                int x = base+i, r = x+step, last = j+1 == n;
                int s = last ? r : r+2*step;
                int sign = __builtin_parity((unsigned)i) ? -1 : 1;
                word a = w[x]-w[s], ra = z[x]+z[s];
                word b = last ? a : w[x+2*step]-w[r];
                word rb = last ? ra : z[x+2*step]+z[r];
                sum q = (sum)a*b, p = (sum)w[r]*w[s];
                score += sign*q;
                total += magnitude(q);
                error += magnitude(a)*rb + magnitude(b)*ra + (sum)ra*rb;
                value += sign*p;
                absolute += p;
                lost += (sum)w[r]*z[s] + (sum)w[s]*z[r] + (sum)z[r]*z[s];
            }
            out[0] = j;
            out[1] = base;
            if (score <= error || value <= lost) return 3;
            ++rows;
            if (precision*(score-error) < flips*(total+error))
                flips = (int)(precision*(score-error)/(total+error));
            if (precision*(value-lost) < mass*(absolute+lost))
                mass = (int)(precision*(value-lost)/(absolute+lost));
        }
    }
    if (rows != dim/2) return 4;
    out[0] = rows; out[1] = flips; out[2] = mass;
    return 0;
}
