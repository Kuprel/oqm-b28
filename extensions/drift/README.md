# A bound on excess marks would prove a single transition

[Mean excess](DriftMean.lean) · [Interval theorem](DriftReturn.lean) · [Integer criterion](DriftInteger.lean) · [Kernel replay](records/replay.log)

Use the [marked paths on a cut](../accum/README.md). Starting empty, how many more forward marks does a path have on average than a path starting at a singleton? A **fixed upper bound** along suitable sequences would suffice to prove the single transition. The bound can be arbitrarily large.

More precisely, let $n$ count free bits and $k$ steps. Each mark carries weight $t>0$ and both final states are unrestricted. The singleton ensemble includes all choices of the one occupied starting bit. Normalize each ensemble by its own total weight. Write $E_{n,k}(t)$ for the mean number of forward marks from the empty start minus the corresponding mean from the singleton start.

Suppose the periodic energy density becomes positive again above its first zero. [Drift.large_excess](DriftMean.lean) proves that there is a fixed $x>0$ such that **for every real $d\ge0$** there is a nondegenerate closed interval $[b,c]$ with $x<b<c<1$ on which

$$
 E_{n,k}(t)>d.
$$

This holds at all sufficiently large cuts $n$, for every $t$ on the interval, and for all sufficiently large lengths $k$ depending on $n,t$. The interval may depend on $d$. Thus even a large constant excess, uniformly allowed, would be insufficient for a return.

## An integer version

Pair one path from each ensemble and condition on $i$ marks in total. Use the [polynomials](../accum/AccumPairs.lean) $A_k,B_k$ for the number of ways to distinguish a forward mark on the singleton or empty path respectively. The new reference count is the number of pairs with **no choice of a distinguished mark**,

$$
 Z_k=S(V_k)H(V_k),\qquad V_k=W(t)^k\mathbf1.
$$

Here $H$ reads the empty entry and $S$ sums the singleton entries. The weighted excess equals $(B_k-A_k)/Z_k$ evaluated at $t$. At a given mark count the excess instead uses the three coefficients at that index.

Fix any nonnegative integer $d$, independent of both lengths. [Drift.single_integer](DriftInteger.lean) shows that the following test suffices for a single transition. For arbitrarily large $n$, for arbitrarily large $k$ at each such cut, require

$$
 [t^i]B_k\ \le\ [t^i]A_k+d[t^i]Z_k
 \qquad(0\le i\le 2k).
$$

This condition allows $d$ extra choices per pair. The [earlier test](../accum/README.md) used a fraction below one half of a count with two empty starts. [Drift.single](DriftReturn.lean) also gives a test using only polynomial evaluations at rational $t$. Proving a bound on the excess at unbounded sizes remains open.

## The exact limit

Let $D=D_n(t)$ be the signed charge, $u$ its positive unit ground vector for $D^2$, $Du=s u$, and $\Gamma=\partial_t D$. With $n>0$, write $\sigma=\langle u,\Gamma u\rangle$ and $R=S(u)/H(u)>0$. The [mean limit](DriftMean.lean) is

$$
 \lim_{k\to\infty} E_{n,k}(t)=\frac{1-\sigma}{2R},
 \qquad tR=s+1-t.
$$

The formula applies at every positive $t$, including couplings where $s$ is nonzero. Normalize $W$ by its actual leading eigenvalue $\lambda=1+n(2+t)^2+(t-1)^2-s^2$. Set $P=W/\lambda$, $M=4C/\lambda$ for the forward move $C$, and $D'=D-sI$. Then $D'u=0$. Subtracting the scalar leaves the [commutator](DriftExchange.lean) unchanged,

$$
 D'M-MD'=PF-FP,
$$

where $F$ is the [forward-move involution](../arrow/ArrowShift.lean). The same centering cancels between the two terms of the empty-row determinant. The [sum over all positions](DriftProduct.lean) now gives

$$
 \lim_k 2\lambda^{-2k}(A_k-B_k)(t)
     =(\sigma-1)\langle u,\mathbf1\rangle^2H(u)^2,\qquad
 \lim_k\lambda^{-2k}Z_k(t)
     =R\langle u,\mathbf1\rangle^2H(u)^2 .
$$

Both limits use powers of all lengths. The positive denominator justifies the quotient.

## From a second transition to excess of any size

Choose a point $x$ of positive density strictly between the [limiting extreme roots](../roots/README.md). Write $N=n+1$ and $K=16d/x$. The [relative energy argument](DriftWindow.lean) supplies an interval to the right of $x$ and $r>0$ on which every unit trial $v$ for the one-pin charge $D+L$ within $r$ of its minimum normalized cost satisfies

$$
 \frac{2}{N}\langle(D+L)v,\Gamma v\rangle
      +\frac{2K}{N}\lVert(D+L)v\rVert^2\le-2r
$$

at every sufficiently large cut. Here $L$ is parity and cost is squared norm divided by $N$. Since $L$ is an isometry, [Drift.near_cost](DriftPin.lean) puts $u$ in this set once $r\sqrt N\ge8$.

The response bound first gives $\lVert(D+L)u\rVert\ge r\sqrt N$. The vacuum equation forces $s\ge-1$, so $s\ge2$. Now $\lVert(D+L)u\rVert^2\ge s^2/4$ and $|\langle Lu,\Gamma u\rangle|\le\sqrt N$. Substitution gives the [strict estimate](DriftCost.lean) $\sigma<-(K/4)s$. Since $R\le 2s/x$, the limiting mean excess exceeds $d$. This yields the interval theorem. A strict weighted violation at a positive parameter requires a strict violation at some integer coefficient.

## Verification

The [audit](DriftAudit.lean) covers 48 theorems. The [kernel replay](records/replay.log) covers 929 declarations across 95 modules against the base library. Follow the [base build instructions](../../README.md#verify-the-proofs) with the pinned toolchain. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/drift/check.py
~~~

The checker accepts `--lake` for a separate directory with the same prerequisite outputs.
