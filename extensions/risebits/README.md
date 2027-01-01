# Strict rise of local slopes toward the center

[Combined proof](RiseBitsProfile.lean) · [Statement](RiseBitsShape.lean) · [Error estimate](RiseBitsError.lean) · [Root transfer](RiseBitsTransfer.lean) · [Audit](RiseBitsAudit.lean) · [Kernel replay](records/replay.log)

For every cut on $3\le n\le16$ free bits (4 through 17 sites), Lean proves a strict spatial ordering of the local derivative contributions. This applies at every positive determinant root, for every positive unit kernel vector $u$. Put $w_i=u^{\mathsf T}\gamma_i u$ for $0\le i\le n$.

* Every $w_i$ is positive.
* $w_i<w_{i+1}$ when $2i+1<n$. The [reflection theorem](../mirrorsite/README.md) gives the decreasing side and equality of the two central values when $n$ is odd.
* The [bond terms](../bondmoment/README.md) satisfy $b_i>b_{n-1-i}$ for $2i+1<n$, and their spatial moment is strictly positive.

The reflected order is a sufficient test for a single transition if it holds along an unbounded sequence of cuts at every interior root. These finite checks leave the unbounded case open. The [earlier site certificates](../sitebits/README.md) also treat directed perturbations.

## How the comparison works

For an [enclosed root](../cutseq/README.md), the existing certificate gives integer vectors $W,Z$ and a positive rescaling $v$ of $u$ with $|v_x-W_x|\le Z_x$. We check the extra radius condition $Z_x<2^{65}$. The center bound is $|W_x|\le 2^{113}$.

For each position in the left half Lean computes

$$
s_i=\left\lfloor\frac{W^{\mathsf T}\gamma_i W}{2^{204}}\right\rfloor
$$

using [packed products](../cutdot/README.md). Changing from $W$ to $v$ affects each product by at most $2^{180}$. For $n\le25$ the total change is at most $2^{205}$. [Theorem close](RiseBitsApprox.lean) therefore gives

$$
(s_i-2)2^{204}\le v^{\mathsf T}\gamma_i v<(s_i+3)2^{204}.
$$

A difference of at least five between consecutive samples suffices. The scale cancels when comparing the slopes. See [the 16-bit checks](RiseBitsN16.lean) and [the combined proof](RiseBitsProfile.lean).

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/risebits/check.py
~~~

The checker rebuilds dependencies, audits 122 statements and replays all 255 declarations in 21 modules.
