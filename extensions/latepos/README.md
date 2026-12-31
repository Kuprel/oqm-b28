# A lower bound on the insertion position

[Main implication](ReachReturn.lean) · [Site estimate](ReachExposure.lean) · [Finite bound](ReachDistance.lean) · [Replay](records/replay.log)

Suppose the density is positive somewhere between its first zero and $1/2$. At every sufficiently large cut of $n$ bits, [Reach.necessary](ReachReturn.lean) gives a positive determinant root $t\le1$ strictly between the extreme roots and a position $k>0$ with

$$
 k\ge \left\lfloor\sqrt{n/8}\right\rfloor .
$$

Inserting a forward move there must strictly decrease the singleton fraction for **every sufficiently long even suffix**. The earlier [single-insertion theorem](../arrow/README.md) allowed any $k>0$. The new conclusion guarantees at least one loss at a distance growing with the cut size. It does not assert that earlier positions always pass.

Equivalently, in [Reach.single](ReachReturn.lean) it suffices to check the insertion comparison for $k>0$ with $n<8(k+1)^2$. For each such position one needs arbitrarily long even suffixes at the relevant roots, on an unbounded sequence of cuts. These comparisons remain unproved.

## Controlling a single site

We use the notation of the [insertion theorem](../arrow/README.md). At a positive root take a positive unit kernel vector $u$ of the signed charge. Write $v_k=W^k e_\varnothing$ for the vector of path counts from the empty configuration, and $\lambda=1+n(2+t)^2+(t-1)^2$. Then $Wu=\lambda u$.

Let $P_i$ keep just the configurations in which bit $i$ is set. Suppose $x$ is nonnegative and both $u+x$ and $u-x$ have nonnegative Walsh transforms. The [site estimate](ReachExposure.lean) is

$$
 \lambda\langle P_i v_k,x\rangle
 \le (8+4t)k\langle v_k,u\rangle.
$$

In particular it applies when $x$ is any of the translates of $u$ used below, including translates by a single bit. Indeed, $u$ has a [nonnegative transform](ReachGround.lean) by taking the long-walk limit of a free endpoint. Translating its argument can only [change Fourier signs](ReachOrder.lean).

To see the estimate, let $J_i$ flip bits $i$ and $i+1$, omitting missing bits. For nonnegative $v$ we have the [entrywise inequality](ReachCrossing.lean)

$$
 P_i Wv\le W P_i v+(4+2t)(J_i v+J_{i-1}v),
$$

where the second translate is omitted at $i=0$. Only those two pairs can create a set bit at $i$. Each translate paired with $x$ costs at most $\langle v_k,u\rangle$ when $v=v_k$, by the Fourier bound. In the other term, moving $W$ to the right and dividing by $\lambda$ gives another admissible test vector. Iteration from $P_i v_0=0$ proves the claim.

## The early part of the walk

Let $F$ be the one-sided involution from [ArrowShift](../arrow/ArrowShift.lean). The commutator $[F,W]=FW-WF$ has a local bound. With $X_i$ the flip of bit $i$ and missing flips equal to the identity, put

$$
 L(u)=\sum_{i=0}^{n-1} P_i (X_i+X_iJ_{i+1}+X_{i+1}+X_{i+2})u.
$$

The [block recurrences](ReachBrackets.lean) and the [absolute-value estimate](ReachDrift.lean) give

$$
 |[F,W]u|\le 8L(u)+4t(u+X_0u)
$$

entrywise. The site estimate and $n(8+4t)\le 2\lambda$ give $\langle v_k,L(u)\rangle\le8k\langle v_k,u\rangle$. Thus the [total cost](ReachAmount.lean) is at most $(64k+8t)\langle v_k,u\rangle$.

For $f_k=\lambda^{-k}\langle v_k,Fu\rangle$, the commutator gives the difference $\lambda^{k+1}(f_k-f_{k+1})$. Since $f_0=u_\varnothing$ and $\langle v_k,u\rangle=\lambda^k u_\varnothing$, [summing](ReachDistance.lean) yields

$$
 \lambda f_m\ge\big[\lambda-32m(m-1)-8tm\big]u_\varnothing .
$$

This is strictly positive for $t\le1$ and $8m^2\le n$, as $\lambda>4n$. At the [roots forced by a return](../turn/README.md), the even subsequence has a nonpositive limit. Some step after reaching $m$ must decrease $f$, which implies the claimed insertion loss by [Arrow.losses](../arrow/ArrowCompare.lean).

## Verification

The [audit](ReachAudit.lean) covers 90 theorems. The [kernel replay](records/replay.log) covers 710 declarations across 65 modules against the base library. Follow the [base build instructions](../../README.md#verify-the-proofs) using the pinned toolchain. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/latepos/check.py
~~~

The checker accepts `--lake` for a directory with the same prerequisite outputs.
