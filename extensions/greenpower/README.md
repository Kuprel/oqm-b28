# Testing zero density with a scalar inverse moment

[Finite bounds](GreenPowerMass.lean) · [Zero set](GreenPowerThreshold.lean) · [Shorter schedule](GreenPowerShort.lean) · [Polynomial test](GreenPowerChange.lean) · [Single transition](GreenPowerSingle.lean) · [Kernel replay](records/replay.log)

For $0<a<1/2$, let $E_N(a)$ denote the periodic ground energy on $N=n+3$ sites. In the odd sector use the [scaled real matrix](../greenrows/README.md) $M_N(a)$ whose lowest eigenvalue is $NE_N(a)/(2a^2)$. Define

$$
 m_{N,k}(a)=\mathbf{1}^{\top}M_N(a)^{-k}\mathbf{1},
 \qquad S_{N,k}(a)=\left(\frac{N}{2a^2}\right)^k m_{N,k}(a).
$$

**Lean proves that the density at $a$ is zero if and only if $S_{N,N}(a)\ge1$ for every $N\ge3$.** It suffices to pass the test on any unbounded set of sizes. This uses only the sum of the entries of a power of the inverse. In particular it avoids the [obstruction to comparing every entry](../rowslimit/README.md).

## Why it detects a zero

The [inverse](GreenPowerInverse.lean) is entrywise nonnegative and has a strictly positive eigenvector. Applying the finite bounds on sums of powers gives

$$
 1\le E_N(a)^k S_{N,k}(a)\le 2^N .
$$

If the density is zero then $E_N(a)\le\sqrt 2\,a\le3/4$, so the test passes with $S_{N,k}(a)\ge(4/3)^k$. Conversely $S_{N,N}(a)\ge1$ implies $E_N(a)\le2$. Passing on unbounded sizes therefore gives zero density. For a shorter test, take $N=4^d$, $k=\lceil N/d\rceil$, with $d\ge1$. A pass gives $E_N(a)\le2^d$ and $2^d e(a)\le10$. The theorem `short_iff` uses this sublinear number of inverse steps.

## What would finish the interval proof

Let $p>0$ be the first zero. The theorem `criterion` proves that the zero set is $[p,1/2]$ exactly when, for every $0<a<b<1/2$, there are arbitrarily large $N$ with

$$
 S_{N,N}(a)\ge1\quad\Longrightarrow\quad S_{N,N}(b)\ge1.
$$

The sizes can depend on the pair. A [sufficient comparison](GreenPowerCompare.lean) is $m_{N,N}(a)\le c^N m_{N,N}(b)$ at such sizes for some $c\ge0$ depending only on the pair. This gives $a^2 E_N(b)\le 2c b^2 E_N(a)$.

Here is another sufficient test. Use any labelling $\ell$ with [consistent rows](../greenrows/GreenRowsLabels.lean). Put $y=N(1/a-2)/2$. Given the corresponding matrix $B(y)=Z+yV+y^2I$ and a scalar $P(y)>0$ for $y>0$, check [one column at each step](GreenPowerColumn.lean),

$$
 w_0=\mathbf{1},\qquad B(y)w_{j+1}=P(y)w_j,\quad 0\le j<k.
$$

Then $R(y)=\sum_x w_k(\ell(x))=P(y)^k m_{N,k}(a)$, where the sum runs over all odd configurations. A pass is equivalent to nonnegativity of

$$
 Q(y)=(2(N+y)^2)^k R(y)-(NP(y))^k.
$$

If the coefficients of $Q$ are nonnegative below some index $r$ and nonpositive above it, then $Q(y)/y^r$ is nonincreasing on the positive half-line. The sign at $r$ is unrestricted. A pass at $a$ implies one at $b$ because increasing the coupling decreases $y$. The theorems `single_of_changes` and `single_of_short` give the interval conclusion if these certificates exist for unbounded sizes with $k=N$, or for unbounded $d$ with $4^d\le N\le dk$.

**The unbounded-size hypothesis is open.** The [integer calculation](moments.py) uses rotation classes with $k=N$ at the [recorded sizes](verification.log). It checks every row, the polynomial identities, positivity of $P$, the signs of $Q$ and an extra ratio test on $R$ and $P^N$. Its output records the last positive and first negative coefficient indices, with a dash when there is no negative coefficient. This finite calculation runs outside Lean. The Lean reduction does not assume that the proposed denominator is a determinant.

## Reproduction

From the B28 directory with the pinned toolchain,

```sh
nice -n 10 lake build Kitaev.SpinEstimate Kitaev.PeriodicDoublet
nice -n 10 lake env python3 -B extensions/greenpower/check.py
```

The [checker](check.py) rebuilds the extension dependencies, audits 32 statements and replays 87 declarations in eight modules. The optional integer calculation needs Python and python-flint 0.9.

```sh
nice -n 10 python3 -B extensions/greenpower/moments.py 3 4 5 6 7 8 9 10 11 12
```
