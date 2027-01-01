# Checking inverse moments one coefficient at a time

[Recurrence](GreenStreamSeries.lean) · [Scalar identity](GreenStreamColumn.lean) · [Size bound](GreenStreamRate.lean) · [Sign check](GreenStreamFinite.lean) · [Interval theorem](GreenStreamTest.lean) · [Kernel replay](records/replay.log)

The [earlier calculation](../greenhalf/README.md) stored a polynomial at every label. The [new one](columns.cpp) retains just the two preceding orders of coefficients per inverse step. At 14 sites the full calculation used less than 850 MiB. It tested 16,409 coefficients of the threshold polynomial. Lean proves that the coefficient equations and a finite sign check suffice to transfer a pass to higher coupling. The [full](full.log) and [shorter](short.log) integer runs cover 3 through 15 sites. These runs are external to Lean. Control of an unbounded set of sizes remains open.

## How the coefficient calculation works

Let $N=n+3$, $y=N(1/a-2)/2$ and use the [row equations](../greenrows/README.md) for $B(y)=Z+yV+y^2I$. Choose a polynomial $q$ of degree $D$, with nonnegative coefficients and positive leading coefficient. Seek columns $w_0,\ldots,w_k$ with

$$
 w_0=q\mathbf 1,\qquad B(y)w_j=w_{j-1}.
$$

Let $c_{j,\ell}$ denote the coefficient at degree $D-2j-\ell$ of $w_j$. Start each column with two zeros at $\ell=-2,-1$. For $\ell=0,\ldots,D$ read the next coefficient of $q$ in descending degree. For $j=1,\ldots,k$ compute

$$
 c_{j,\ell}=c_{j-1,\ell}-V c_{j,\ell-1}-Z c_{j,\ell-2}.
$$

All values with $\ell+2j>D$ must be zero. This checks the low-degree equations as well as the high-degree ones. The Lean definition `Step` numbers the same equations by ascending degree. The scalar $R(y)$ sums the final column over the odd sector, with the size of each class as its weight. By [the scalar identity](GreenStreamColumn.lean), $R=q\,m_{N,k}$. The proposal $q=P^k$ in the [program](stream.py) is only one choice.

The [coefficient formula](GreenStreamCoefficients.lean) expands

$$
 Q(y)=(2(N+y)^2)^k R(y)-N^k q(y).
$$

It suffices that $Q$ have nonnegative coefficients below some index and nonpositive coefficients above it. [The finite theorem](GreenStreamFinite.lean) proves that the score test $S_{N,k}(a)\ge1$ then passes at every higher coupling below $1/2$ whenever it passes at $a$.

## Fewer inverse steps

Whenever $N\le bk$ and $r2^b\le N$, a pass implies $E_N(a)\le2^b$ and $r\,e(a)\le10$. Taking $N=d2^d$ gives an exact characterization,

$$
 e(a)=0 \quad\Longleftrightarrow\quad
 S_{d2^d,2^d}(a)\ge1\qquad\text{for every integer }d\ge2 .
$$

The [single-transition theorem](GreenStreamTest.lean) allows any schedule with unbounded $r$. The shorter program takes the largest integer $b$ with $b2^b\le N$ and sets $k=\lceil N/b\rceil$. At $N=13$ this uses $k=7$.

## Generating the proposal

For $m$ rotation classes, the [generator](proposal.hpp) applies

$$
 C=\begin{pmatrix}-V&-Z\\ I&0\end{pmatrix}
$$

to the initial column with upper half all ones and lower half all zeros. It takes the first $4m$ scalar projections against a reproducible test row. Berlekamp–Massey gives a recurrence modulo each prime. The generator skips recurrences shorter than $2m$ and lifts the coefficients by the Chinese remainder theorem. The intended $P$ is the characteristic polynomial of $C$. The formula $(2N+1)(N+1)$ bounds the absolute row sums of $B(y)$ on the unit circle, giving a conservative estimate for the number of primes.

The check uses only the output coefficients. It requires the correct signs and degree, and the independent recurrence must end in exact zeros in every class and every column. An identification of $P$ as a determinant is unnecessary. On 3 through 14 sites every proposed coefficient also matched the [determinant interpolation](../greenpower/moments.py). The two methods took about 3 seconds and 22 minutes respectively for the 14-site proposal on one core. The subsequent full column check took about 24 minutes.

At 15 sites the shorter test used eight inverse steps and found the first negative coefficient at index 13,896 in degree 17,536. The full test took about 4 hours 42 minutes with less than 4 GiB of peak memory and found the first negative coefficient at index 21,772 in degree 32,880. Both checked exact termination in all 1,096 classes.

## Reproduction

With the pinned toolchain, run the [checker](check.py) from the B28 directory. It audits 19 statements and replays 71 declarations in six modules.

```sh
nice -n 10 lake build Kitaev.SpinEstimate Kitaev.PeriodicDoublet
nice -n 10 lake env python3 -B extensions/greenstream/check.py
```

The separate polynomial checks use C++17 with 64-bit `unsigned long` and `unsigned __int128`, GMP and Python with python-flint 0.9. Both logs report the last positive and first negative coefficient indices. A dash indicates that no coefficient is negative. The script also verifies the adjacent coefficient ratios of $R$ and $q$.

```sh
cd extensions/greenstream
nice -n 10 c++ -O3 -std=c++17 columns.cpp -lgmp -o columns
nice -n 10 python3 -B stream.py --program ./columns 3 4 5 6 7 8 9 10 11 12 13 14 15
nice -n 10 python3 -B stream.py --program ./columns --short 3 4 5 6 7 8 9 10 11 12 13 14 15
```

Add `--compare` to either Python command to repeat the slower coefficient comparison.
