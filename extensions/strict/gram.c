/* Fused binary64 products for the lower triangles.
   Each path has at most 80 fused steps, 36 additions inside a group
   and 34 additions across groups. Compile without fast-math. */
#include <float.h>
#include <fenv.h>
#include <immintrin.h>
#include <math.h>
#include <stddef.h>
#include <stdlib.h>

enum { TILE = 96, CHUNK = 80, GROUP = 36, MAXN = 96000 };

static size_t smaller(size_t x, size_t y) { return x < y ? x : y; }

static inline void accumulate(size_t n, size_t h,
                              const double *restrict a, const double *restrict t,
                              double *restrict z) {
    __m256d left[6], right[6];
    for (int i = 0; i < 6; ++i) left[i] = right[i] = _mm256_setzero_pd();
    for (size_t k = 0; k < h; ++k) {
        __m256d x = _mm256_loadu_pd(t + 8*k);
        __m256d y = _mm256_loadu_pd(t + 8*k + 4);
        for (int i = 0; i < 6; ++i) {
            __m256d c = _mm256_broadcast_sd(a + i*n + k);
            left[i] = _mm256_fmadd_pd(c, x, left[i]);
            right[i] = _mm256_fmadd_pd(c, y, right[i]);
        }
    }
    for (int i = 0; i < 6; ++i) {
        double *u = z + i*TILE;
        _mm256_storeu_pd(u, _mm256_add_pd(_mm256_loadu_pd(u), left[i]));
        _mm256_storeu_pd(u+4, _mm256_add_pd(_mm256_loadu_pd(u+4), right[i]));
    }
}

static int standard(void) {
    return FLT_RADIX == 2 && DBL_MANT_DIG == 53 && fegetround() == FE_TONEAREST
        && !(_mm_getcsr() & 0x8040);   /* neither flush-to-zero nor denormals-are-zero */
}

/* Multiply X by Y^T in one tile. For a Gram product only the lower
   triangle of each input belongs to L. The upper triangle holds the
   original entries to which the result will be compared. */
static void product(size_t i, size_t j, size_t rows, size_t cols,
                    const double *x, const double *y, size_t stride, int gram,
                    double *t, double *z, double *sum) {
    const size_t depth = gram ? j + cols : stride;
    for (size_t p = 0; p < TILE*TILE; ++p) sum[p] = 0.;
    for (size_t base = 0; base < depth; base += GROUP*CHUNK) {
        size_t top = smaller(depth, base + GROUP*CHUNK);
        for (size_t p = 0; p < TILE*TILE; ++p) z[p] = 0.;
        for (size_t k = base; k < top; k += CHUNK) {
            size_t h = smaller(CHUNK, top-k);
            for (size_t q = 0; q < cols; q += 8) {
                double *b = t + q*CHUNK;
                for (size_t v = 0; v < 8; ++v) {
                    size_t row = j+q+v;
                    size_t count = q+v < cols ? h : 0;
                    if (gram && row+1 < k+count)
                        count = row < k ? 0 : row+1-k;
                    for (size_t w = 0; w < count; ++w) b[8*w+v] = y[row*stride+k+w];
                    for (size_t w = count; w < h; ++w) b[8*w+v] = 0.;
                }
            }
            /* Only columns <= the output row are used, so the masked
               second factor already zeros every unused first factor. */
            for (size_t p = 0; p < rows; p += 6) {
                if (p+6 <= rows) {
                    for (size_t q = 0; q < cols; q += 8)
                        accumulate(stride, h, x+(i+p)*stride+k, t+q*CHUNK, z+p*TILE+q);
                } else {
                    for (size_t u = p; u < rows; ++u)
                        for (size_t v = 0; v < cols; ++v) {
                            double a = 0.;
                            size_t end = gram ? smaller(k+h,j+v+1) : k+h;
                            for (size_t w = k; w < end; ++w)
                                a = fma(x[(i+u)*stride+w], y[(j+v)*stride+w], a);
                            z[u*TILE+v] += a;
                        }
                }
            }
        }
        for (size_t p = 0; p < TILE*TILE; ++p) sum[p] += z[p];
    }
}

/* With k>0 add a rank-k product to the leading m by m block.
   With k=0 instead accumulate the absolute errors of the Gram test.
   The caller provides a separate err vector per thread. */
int tiles(int size, int m, int k, int worker, int workers,
          double *C, const double *diag, const double *X, const double *Y,
          double *err) {
    if (!(standard() && 1 <= size && size <= MAXN && 1 <= m && m <= size &&
          0 <= k && k <= MAXN && (k || size == m) &&
          0 <= worker && worker < workers && workers <= 16)) return 0;
    const size_t n = (size_t)size;
    double *t = calloc(TILE*CHUNK + 2*TILE*TILE, sizeof(double));
    if (!t) return 0;
    double *z = t + TILE*CHUNK, *sum = z + TILE*TILE;
    for (size_t i = worker*TILE; i < (size_t)m; i += workers*TILE) {
        size_t rows = smaller(m-i, TILE);
        for (size_t j = 0; j <= i; j += TILE) {
            size_t cols = smaller(m-j, TILE);
            product(i, j, rows, cols, k ? X : C, k ? Y : C, k ? (size_t)k : n, !k, t, z, sum);
            for (size_t p = 0; p < rows; ++p)
                for (size_t q = 0; q < cols && j+q <= i+p; ++q) {
                    size_t u = i+p, v = j+q;
                    if (k) {
                        C[u*n+v] += sum[p*TILE+q];
                    } else {
                        double a = u == v ? diag[u] : C[v*n+u];
                        double d = fabs(a - sum[p*TILE+q]);
                        err[u] += d;
                        if (u != v) err[v] += d;
                    }
                }
        }
    }
    free(t);
    return 1;
}

/* Infinity norm majorant. The factor and upper reference entries
   must be finite, including the entries masked in product(). */
double discrepancy(int size, int workers, const double *C, const double *err) {
    if (!(standard() && 1 <= size && size <= MAXN && 1 <= workers && workers <= 16))
        return INFINITY;
    const size_t n = (size_t)size;
    double *col = calloc(n, sizeof(double));
    if (!col) return INFINITY;
    double result = INFINITY;
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            double a = fabs(C[i*n+j]);
            if (!(a < 1.e12)) goto done;
            if (j <= i) col[j] += a;
        }
    }
    result = 0.;
    for (size_t i = 0; i < n; ++i) {
        double w = 0., d = 0.;
        for (size_t j = 0; j <= i; ++j) w += fabs(C[i*n+j])*col[j];
        for (int a = 0; a < workers; ++a) d += err[a*n+i];
        double b = 2.*d + 2.*160.*DBL_EPSILON*w + 1.e-90;
        if (!(b >= 0. && isfinite(b))) { result = INFINITY; goto done; }
        if (b > result) result = b;
    }
done:
    free(col);
    return result;
}
