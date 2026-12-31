# One matrix compares two independently chosen couplings

[Seven-bit certificate](ConeTestCase7.lean) · [Finite theorem](ConeTestSizes.lean) · [Comparison](ConeTestCompare.lean) · [Limit criterion](ConeTestGlobal.lean) · [Replay](records/replay.log)

Use the [charge with the last pin removed](../splice/SpliceArm.lean) on $n$ free bits. Write $C(t)$ for this real symmetric matrix and $\Gamma$ for its direction, so $C(y)-C(x)=(y-x)\Gamma$. For $t>0$ the positive unit ground vector of $C(t)^2$ is an eigenvector of $C(t)$ with positive signed eigenvalue $s_n(t)=t\,\mathrm{signal}(t,n)$.

[Theorem range_strict](ConeTestSizes.lean) proves that $s_n$ is **strictly increasing on the whole interval** $[0.098,0.174]$ for every $1\le n\le7$. The largest matrix has 128 rows and columns. This comparison is for a one-pin chain. It does not count roots of the two-pin determinant.

## A certificate for a continuum of comparisons

Set $a=98/1000$ and $b=174/1000$. For each size the witness is a single entrywise nonnegative matrix $X$. Calculate the entrywise maximum $U$ of $C(a)X$ and $C(b)X$, and check

$$
 U_{ij}+U_{ji}<\Gamma_{ij}\qquad\text{for every }i,j.
$$

[The comparison](ConeTestCompare.lean) holds even for arbitrary strictly positive vectors $u,v$ satisfying $C(x)u\ge0$ and $C(y)v\ge0$ at **different** couplings $x,y\in[a,b]$. Indeed $C(x)X\le U$ and $C(y)X\le U$ by affinity. Consequently

$$
 u^\top\Gamma v>(C(x)u)^\top Xv+(C(y)v)^\top Xu\ge0.
$$

For the two ground vectors and $x<y$ this gives

$$
 (s_n(y)-s_n(x))\,u^\top v=(y-x)\,u^\top\Gamma v>0.
$$

The [global implication](ConeTestGlobal.lean) would settle the single-transition question if such matrices existed at arbitrarily large cuts. The lower endpoint comes from the [proved zero interval](../interval98/Interval98Bracket.lean). The upper endpoint exceeds the reciprocal parameter of the first zero. The existence of certificates for unbounded sizes is open.

## How the integers are checked

Linear programming supplied candidates. The Lean proof needs only the integers. Each column of $10^{10} X$ is a natural number in base $2^{40}$, with its first entry in the least significant digit. The first bit of a configuration is its least significant bit. [Unpacking and enumeration](ConeTestRun.lean) visit every row and column.

The [integer product](ConeTestProduct.lean) follows the block recursion for $C(t)$. Its inputs are the numerators 98 or 174 and denominator 1000. A second evaluation with inputs 1 and 0 gives the direction. The [entry checker](ConeTestColumns.lean) compares the symmetrized maxima with $10^{13}\Gamma_{ij}$, entirely in integer arithmetic. Each finite run uses kernel reduction. No solver or floating-point output is trusted by the proof.

## Verification

The [audit](ConeTestAudit.lean) covers 36 theorems. [Kernel replay](records/replay.log) checks 252 declarations across 25 modules against the previously verified libraries. The three entries reported outside the kernel are Lean-generated `_unsafe_rec` helpers for `applyInt`, `index` and `allRows`. The kernel replays the definitions themselves and all the certificate proofs. Follow the [synthesis guide](../synthesis/README.md) through the zero interval at $0.098$ using the pinned Lean version. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/conetest/check.py
~~~

The checker accepts `--lake` for an alternate directory containing the prerequisite outputs. Allow extra memory for the seven-bit reduction.