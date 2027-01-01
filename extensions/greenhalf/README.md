# Computing a scalar inverse moment in half as many steps

[Symmetry and pairing](GreenHalfForm.lean) · [Scalar theorem](GreenHalfScalar.lean) · [Shorter calculation](GreenHalfColumn.lean) · [Interval criterion](GreenHalfLimit.lean) · [Replay](records/replay.log)

Consider the [scalar test for zero density](../greenpower/README.md). For a ring of $N=n+3$ sites and exponent $k$, put $i=\lfloor k/2\rfloor$, $j=\lceil k/2\rceil$. The physical matrix $M$ is symmetric. Consequently

$$
 \mathbf 1^\top M^{-k}\mathbf 1=
 (M^{-i}\mathbf 1)^\top(M^{-j}\mathbf 1).
$$

This identity holds on the full odd sector. The compressed matrix $B(y)$ can be asymmetric. Use any [partition with consistent rows](../greenrows/README.md), with labels $\ell(x)$ and $y=N(1/a-2)/2$.

## What to check

Choose a scalar $P(y)>0$ for $y>0$, set $w_0=\mathbf 1$, and verify

$$
 B(y)w_{r+1}(y)=P(y)w_r(y), \qquad 0\le r<j.
$$

Only the last two columns are needed to form

$$
 R(y)=\sum_x w_i(y)_{\ell(x)}w_j(y)_{\ell(x)}.
$$

The sum runs over odd configurations. Equivalently, multiply each term in the reduced sum by the size of its class. When $k$ is even, this is a weighted sum of squares.

Lean proves that $R=P^k m_{N,k}$ for the [inverse moment](../greenpower/GreenPowerMass.lean). More generally, the [scalar theorem](GreenHalfScalar.lean) accepts any $D>0$ and $R=Dm_{N,k}$. Check that

$$
 Q(y)=(2(N+y)^2)^k R(y)-N^k D(y)
$$

has nonnegative coefficients below some index and nonpositive coefficients above it. A pass at a given coupling then implies a pass at any larger coupling in $(0,1/2)$. The [limit theorems](GreenHalfLimit.lean) give a single transition if the test succeeds on unbounded ring sizes with $k=N$, or for unbounded $d$ with $4^d\le N\le dk$.

## What has been checked

The [exact calculation](half.py) uses rotation classes, $k=N$ and $D=P^N$. It checks all odd configurations, weighted symmetry, the polynomial column equations and the signs. It also tests the adjacent ratios of coefficients of $R$ and $D$. The [log](verification.log) covers $3\le N\le13$. For $3\le N\le12$ it matches the [full-depth run](../greenpower/verification.log). For $N=13$ there are 316 classes. Seven column solves suffice, and the last positive and first negative coefficients of $Q$ occur at indices 5712 and 5713.

The finite calculations are external to Lean. The unbounded-size hypothesis remains open.

## Reproduction

Run from the B28 directory with the pinned Lean toolchain. The [checker](check.py) audits 13 statements and replays 37 declarations across four new modules.

```sh
nice -n 10 lake build Kitaev.SpinEstimate Kitaev.PeriodicDoublet
nice -n 10 lake env python3 -B extensions/greenhalf/check.py
```

The optional exact calculation uses Python with python-flint 0.9. Peak resident memory for the reference run was under 8 GiB.

```sh
nice -n 10 python3 -B extensions/greenhalf/half.py 3 4 5 6 7 8 9 10 11 12 13
```
