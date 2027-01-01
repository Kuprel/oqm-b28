# A limit on the Green matrix approach

[Main theorem](GreenLimitFinal.lean) · [Source symmetry](GreenLimitFibers.lean) · [Response estimates](GreenLimitSeparate.lean) · [Audit](GreenLimitAudit.lean) · [Replay](records/replay.log)

For **every ring with $N\ge10^{130}$ sites**, every allowed common source and every $0\le C\le1.0055$, the [entrywise Green comparison](../green/GreenOrder.lean) fails for the pair

$$
 \alpha=9/20,\qquad \beta=5/11.
$$

In Lean, `excludes` proves this finite statement, `not_along` rules out such comparisons along any unbounded set of sizes, and `bounded` rules out the [all-coupling coefficient certificate](../green/GreenCheck.lean) at unbounded sizes. The size threshold is sufficient for this argument. Smaller rings can still satisfy the comparison, as in the [3 through 12 site proof](../greendozen/README.md).

The distinction matters for B28. Both couplings have **positive** energy density by the [six-site bound](../../Kitaev/SpinBase.lean). We have ruled out a comparison on the whole positive cone. The corresponding comparison between ground states, larger constant factors and comparisons restricted to the unresolved range of couplings remain open.

## How the common source is constrained

Work on odd occupation in the alternating gauge and write $A_a=2H_a/a^2$ in that gauge. The source $P$ is symmetric and entrywise nonnegative with a positive reference entry. The Green matrices $G,H$ are symmetric and solve $G A_\alpha=P$, $H A_\beta=P$ on this sector. [Transposition](GreenLimitSource.lean) gives the right actions and implies that $P$ commutes with both $A_\alpha$ and $A_\beta$ after restriction. The [row formulas](GreenLimitRows.lean) give

$$
 A_{1/2}=10 A_\beta-9 A_\alpha+\tfrac2{45}NI.
$$

The kernel of $A_{1/2}$ consists of the constants by the [maximum principle for allowed pair flips](GreenLimitKernel.lean). Hence $P\mathbf{1}=c\mathbf{1}$ for some $c>0$. Also $P A_\alpha\mathbf{1}=c A_\alpha\mathbf{1}$ and $A_\alpha\mathbf{1}$ is a nonconstant affine function of the occupation number. Summing $P_{ij}(v_i-v_j)^2$ over $i,j$ for $v=A_\alpha\mathbf{1}$ gives zero. Thus $P_{ij}$ vanishes between different occupation numbers.

Take $u$ with amplitude 2 for each empty site and 1 for each occupied site, multiplied over the ring and restricted to odd occupation. The source therefore satisfies [P u=c u$](GreenLimitTrial.lean) for the same $c$, even if its entries depend on the ring size.

## Two different responses

Set $w_\alpha=(N/c)Gu$, $w_\beta=(N/c)Hu$, restricted to odd occupation. They solve $A_a w_a=Nu$. The [energy lower bound](GreenLimitSize.lean) implies $\|w_a\|\le10^{56}\|u\|$ at both couplings. The [concentration estimate](../conelimit/ConeLimitFluct.lean) for the product vector gives, for either $w=w_a$,

$$
 \left|\langle w,A_bu\rangle-\mu_b N\langle w,u\rangle\right|
 \le 10^{-5}N\|u\|^2,\qquad
 \mu_{5/11}=29/125,\quad\mu_{1/2}=36/125.
$$

Use symmetry to replace $\langle w_a,A_a u\rangle$ by $N\|u\|^2$. At $\alpha$ use the affine identity above as well. The resulting bounds are

$$
 \langle w_\alpha,u\rangle>4.3342\|u\|^2,\qquad
 \langle w_\beta,u\rangle<4.3104\|u\|^2.
$$

Since $1.0055\cdot4.3104<4.3342$, entrywise domination $G_{ij}\le C H_{ij}$ on odd occupation is impossible. All decimals in the proof denote exact rationals.

## Verification

From the B28 directory with the pinned Lean toolchain,

```sh
nice -n 10 lake build Kitaev.SpinBase Kitaev.Modulus Kitaev.GroundMomentum Kitaev.PeriodicDoublet
nice -n 10 lake env python3 -B extensions/greenlimit/check.py
```

The [checker](check.py) rebuilds the extension dependencies, audits 55 statements and replays 89 declarations across eleven modules.
