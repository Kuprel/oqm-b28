# Independent integer checks for the signed cuts

[Integer arithmetic](exact.c) · [Driver](quick.py) · [Comparison](compare.py) · [Matched records](cross.log) · [Regression tests](regression.py) · [Test log](regression.log)

This is a faster second implementation of the [certificate checks](../cutdata/verify.py) and [local sign checks](../cutlocal/signs.py). It accepts three-vector certificates for 2 through 26 free bits and computes both sign margins to nine decimal places by rounding down. The comparison log matches the two archived lines, including the full SHA-256 digest, at each size from 2 through 25 free bits. The Lean verifiers read their own inputs and do not depend on these C computations for correctness.

## Square of the charge

Let $S=2^{96}$, $p$ be the integer center, $N=n+1$ and $D=S D_n(p/S)$. For a bit string $x$, write $b=x_{n-1}$, $k=\sum_{i=0}^{n-2}x_i$, $x_{-1}=0$ and $f_i$ for the mask flipping bits $i,i+1$, truncated at the right boundary. Instead of applying $D$ twice, the checker expands

$$
(D^2 z)_x =
  (Np^2+S^2-2pS+4S(p+S)k+4pSb)z_x
  -2S\sum_{i=0}^{n-1}(p+2Sx_{i-1})z_{x\oplus f_i}.
$$

Nonadjacent flips cancel by anticommutation. Adjacent flips contribute the displayed negative coefficient because the first flip changes the coefficient of the second. This formula avoids storing an intermediate vector of large integers.

The checker first validates the header and all entries. The nonnegative vectors obey $z\le w\le2^{112}$ and the signed slope vector must satisfy $|y|\le2^{119}$. The absolute row sums for the two unscaled charge components are at most $2N$ and $N$, so the sums over 128-bit words fit signed 128-bit arithmetic. With $p,h\le S$, products in the residual, square and barrier tests fit 384 signed bits. For every slice there are at most $2^{25}$ summands. Each of the individual products is at most $2^{226}$ in absolute value and the final ratio uses a factor $10^9$, within the 320 signed bits allocated for those expressions.

## Reproduction

Use a little-endian machine, Python 3 with NumPy, and Clang supporting signed 384-bit integers. Set `B28_CLANG` if needed. The regression suite enables traps for undefined behavior. It compares 2,094 results with the Python implementations, including altered headers, lengths, signs and coefficients.

~~~sh
nice -n 10 python3 -B extensions/cutcheck/regression.py
nice -n 10 python3 -B extensions/cutcheck/quick.py "$dir/cut20.bin"
nice -n 10 python3 -B extensions/cutcheck/compare.py "$dir" 20
~~~

Use the [three-vector inputs](../cutdata/README.md) in the indicated directory. The comparison also accepts the three normalized pieces named e.g. `cut25-w.bin`, `cut25-y.bin` and `cut25-z.bin`. It checks equality with archived results, so it requires the same inputs as the original run. The direct checker accepts regenerated certificates with different hashes.
