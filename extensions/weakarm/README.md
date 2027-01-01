# Restrictions from both shorter chains and both gaps

[Separation](WeakArmSplit.lean) · [Arm energies](WeakArmEnergy.lean) · [Two-vector bound](WeakArmMix.lean) · [Projection](WeakArmGap.lean) · [Combined estimate](WeakArmLimit.lean) · [Transition](WeakArmTest.lean) · [Replay](records/replay.log)

The [weakened bond theorem](../weakbond/README.md) shows what a return to positive density would require at every sufficiently large cut. There would be an interior root at some $t=1/\alpha-2>0$ with unit positive kernel vector $u$ and another zero after reducing one bond from strength $1$ to $h<1$, with unit positive kernel vector $v$. The bond $i$ minimizes the expectation $k=u^\top J_i u$ among the bonds and satisfies $k<0$ and $0<i<n/2$. The vectors also satisfy $u^\top J_i v=0$.

This extension in Lean restricts $h$ using the lengths of the chains on either side of that bond. Let $a$ and $b$ be the positive signed values for the [one-pin arms](../splice/README.md) on $i$ and $n-1-i$ free bits, respectively, at the same $t$. Write $d=a^2+b^2$ and $r=u^\top v$. Then

$$
 2t^2 \le d < h^2,\qquad
 (h-d)^2 r^2 \le (1-d)(h^2-d).
$$

For **either** squared charge let $c\ge0$ be any lower bound on its spectrum orthogonal to its kernel vector. Then

$$
 c d\le (h-d)^2,\qquad c k^2\le(1-h)^2,\qquad
 \sqrt{c}\,(\sqrt d-k)\le 1-d .
$$

The last inequality eliminates the unknown strength $h$. The theorem `single` allows a choice at each candidate bond. It suffices to violate that inequality at the original root, or exclude a second zero in the strict range $\sqrt d<h<1$. Proving such a test at arbitrarily large sizes remains open.

## Why the bounds hold

For $A=D+J_i$, removing the bond gives a sum of anticommuting terms acting on the two arms and a junction bit. The square is a sum of two independent squared charges. Lean constructs a strictly positive product eigenvector for $A^2$ with eigenvalue $d$ and proves the lower bound on every vector by the quadratic form. The junction need not be central.

Use $Au=J_i u$ and $Av=hJ_i v$. Testing $\|Az\|^2\ge d\|z\|^2$ at $z=v-xu$ for every real $x$ gives

$$
 (1-d)x^2-2(h-d)rx+h^2-d\ge0 .
$$

The discriminant bound and $r>0$ make the lower bound on $h^2$ strict. Projecting either kernel vector off the other gives $c(1-r^2)\le(1-h)^2$. Orthogonality of $J_i u$ to $v$ gives $k^2\le1-r^2$, while the discriminant implies $(h-d)^2(1-r^2)\ge d(1-h)^2$. Combining the bounds gives the claims.

## Reproduction

With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/weakarm/check.py
~~~

The checker rebuilds the dependencies and six modules, audits 23 statements and replays 40 declarations.
