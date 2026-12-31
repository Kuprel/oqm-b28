# How many grid points would have large excess?

[Main theorem](CascadePower.lean) · [Tail bound](CascadeTail.lean) · [Integer tests](CascadeInteger.lean) · [Kernel replay](records/replay.log)

Consider a pair of walks on $n$ bits. One starts empty and one starts at a singleton, summed over all singleton choices. Both have length $k$ and unrestricted ends. At parameter $t>0$, give each mark weight $t$. Write $E_{n,k}(t)$ for the expected number of forward marks from the empty start minus the expected number from the singleton start, each with its own normalization. The [previous theorem](../drift/README.md) showed that a fixed upper bound would suffice to settle the single-transition question.

The allowance can grow with the cut size. Large excesses would also have to occur at many different rational couplings.

## A test allowing exceptions

Let $N=n+1$. Evaluate the mean excess at $t=j/N$, $1\le j\le N$. For any fixed integer $m\ge0$, count the points where

$$
 E_{n,k}(j/N)>m\lfloor\log_2 N\rfloor .
$$

It suffices to count only grid points strictly between the [limiting extreme roots](../roots/README.md). Counting all $N$ points gives a stronger test using rational arithmetic alone.

[Theorem single_sparse](CascadePower.lean) proves that the zero set is an interval if this count is at most

$$
 B\,N^{1-1/v}
$$

for arbitrarily large $n$ and, at each such cut, arbitrarily large $k$. Here $B$ is any fixed nonnegative integer and $v$ any fixed integer at least four. Thus one may allow any fixed power strictly below one. For example, even an exceptional set of size $100N^{0.99}$ would be small enough. Establishing this bound at unbounded lengths is open.

The contrapositive is local. If the energy density becomes positive again after the first zero, there is a **single** $r$ between the limiting roots, with zero density, such that every left neighborhood of $r$ contains more than $BN^{1-1/v}$ violations at all sufficiently large $n$, then all sufficiently large $k$ depending on $n$. This follows from [forced_tail](CascadeTail.lean) and [Tail.many](CascadePower.lean).

## A test using integer coefficients

Take the [pair counts](../drift/DriftInteger.lean) $A_k,B_k,Z_k$ distinguished on the singleton walk, distinguished on the empty walk and undistinguished, respectively. Then $E_{n,k}=(B_k-A_k)/Z_k$. One sufficient test for the single transition is

$$
 [t^i] B_k\le [t^i] A_k+
 m\lfloor\log_2 N\rfloor [t^i] Z_k\qquad(0\le i\le2k)
$$

for some fixed $m$ at arbitrarily large cuts and arbitrarily large lengths per cut. [Theorem single_integer](CascadeInteger.lean) gives this version. A violation at a positive parameter requires a violation of the integer test at some index.

## Why a power of the grid size appears

Write $s(t)$ for the signed value of the charge $D_n(t)$ in its positive unit ground vector $u$, and $\sigma=\langle u,\Gamma u\rangle$ with $\Gamma=\partial_tD_n$. For a step from $b$ down to $a=b-h$, $0\le h\le1/N$, use the ground vector at $b$ as a trial at $a$. The [supporting parabola](CascadeHeight.lean) gives

$$
 s(a)^2\le s(b)^2-2hs(b)\sigma+Nh^2,\qquad |\sigma|\le\sqrt N .
$$

Fix $g\ge1$ with $9e^{2g}\le N$. Put $z=Ne^{-2g}$ and $L(t)=\log\max\{z,s(t)^2\}$. The [general bound](CascadeDrop.lean) is $L(a)-L(b)\le(1+2e^g)h$. If $s(b)\le2$, then $s(b)\ge-1$ by the vacuum equation and $s(a)^2\le9$, so the logarithm cannot increase. At a zero of the bulk density the [one-pin estimate](../splice/README.md) gives $|s|\le2$.

Suppose $x\le a$, $x>0$, $s(b)>2$ and $E_{n,k}(b)\le d$. Once $k$ is sufficiently large the [mean limit](../drift/DriftMean.lean) at $b$ differs from the finite excess by less than one. With $R=(s(b)+1-b)/b\le2s(b)/x$ we get

$$
 \frac{1-\sigma}{2R}<d+1,\qquad
 L(a)-L(b)\le\left(1+\frac{8(d+1)}x\right)h .
$$

The [second estimate](CascadeCharge.lean) follows by substitution in the parabola. Only finitely many grid points are used at each $n$, so the same sufficiently long walk lengths work for all points and all thresholds.

If there is a second transition, choose a positive-density interval with right endpoint $r$ of zero density in the variable $t=1/\alpha-2$. Fix any $M\ge0$. [Choose $x$](CascadeWindow.lean) inside that interval close enough to $r$ for the sum of the last bounds to be at most $g/2$ whenever $0\le d\le Mg$. At $x$ we have $s(x)^2\ge cN$ eventually for some $c>0$, so [the total increase](CascadeLevel.lean) of $L$ from $r$ back to $x$ is at least $g$ for $g\ge-\log c$.

Clip the grid to $[x,r]$ and [sum the estimates](CascadeSum.lean). The missing $g/2$ must come from steps with endpoints of excess greater than $d$. Each contributes at most $3e^g/N$. Thus for a fixed cutoff $G$ and every $G\le g$ with $9e^{2g}\le N$, [the count](CascadeTail.lean) is at least

$$
 \frac{gN}{6e^g}.
$$

For the power bound take $g=(\log N)/v$, $M=vm/\log 2$ and $d=m\lfloor\log_2 N\rfloor$. The lower bound becomes $(\log N)N^{1-1/v}/(6v)$ and eventually beats any fixed multiple of $N^{1-1/v}$.

## Verification

The [audit](CascadeAudit.lean) lists 49 theorems. The [kernel replay](records/replay.log) checks 1021 declarations across 106 modules against the base library. Follow the [base build instructions](../../README.md#verify-the-proofs) with the pinned toolchain. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/cascade/check.py
~~~

The checker accepts `--lake` for a separate directory with the same prerequisite outputs.
