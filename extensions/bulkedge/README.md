# Finite rings at arbitrary bulk density

[Overlaps](BulkEdgeSupport.lean) · [Majorana products](BulkEdgeMonomial.lean) · [End operators](BulkEdgeBits.lean) · [Square bound](BulkEdgeBound.lean) · [Trial state](BulkEdgeTrial.lean) · [Interpolation](BulkEdgeUniform.lean) · [Intervals](BulkEdgeIntervals.lean) · [Replay](records/replay.log)

Let $e=e(\alpha)$ denote the limiting energy per site and $E_N=E_N(\alpha)$ the **total** periodic ground energy on $N$ sites. The bounds hold whether or not the bulk energy density vanishes.

## Bounds for every length

For $N\ge4$ and $0.46\le\alpha\le x$ we have

$$
E_N < (N-2)e + c + k\sqrt e .
$$

| $x$ | Trial parameter $t$ | $c$ | $k$ |
|---|---|---|---|
| $0.464$ | $0.283035$ | $0.144904052$ | $1.139$ |
| $0.467$ | $0.277782$ | $0.148946006$ | $1.125$ |
| $100000/212943$ | $0.2732675$ | $0.152468363$ | $1.112$ |
| $0.47$ | $0.272596$ | $0.15299639$ | $1.11$ |
| $8000/16801$ | $0.262161$ | $0.161339073$ | $1.082$ |
| $1/2$ | $0.224745$ | $0.193813783$ | $0.985$ |

In particular, at $0.46\le\alpha\le0.47$, a verified lower bound

$$
E_N\ge (N-2)u^2 + 0.15299639 + 1.11u,\qquad u\ge0,
$$

would prove $e>u^2$. This is a sufficient test. No such finite lower bound is assumed.

## Why the error stays bounded

Use the [translation-invariant state](../bulkstate/README.md) $\phi_\alpha$ and its two-site field $g=1-\alpha+\alpha\phi_\alpha(Z_0+X_0X_1)$. The open square on $N$ sites has expectation

$$
2(N-2)e+\alpha^2+2(1-\alpha)g.
$$

The [joint trial](../interference/README.md) also uses an odd operator supported near both ends of a block. A count based only on the length of the block would give a growing error. The operator is a sum of two single Majoranas and two products of three Majoranas. For each summand, any fixed translate anticommutes with all but at most one or three translates of the same summand, respectively. The proof counts the possible overlaps of Majoranas of the same type.

Writing $S_d$ for the sum of $d+1$ translates of the padded test $A$, the resulting estimates are

$$
\phi_\alpha(S_d^2)\le32(d+1),\qquad
\phi_\alpha(\{Q,A\})^2\le256 e.
$$

The second inequality uses the [local charge estimate](../bulkstate/BulkWard.lean). Both constants are independent of the distance between the ends.

## Before interpolation

For $0\le\alpha\le1/2$, arbitrary real $t$, $D=1+2t^2$, and $C=\alpha^2+(1-3\alpha)^2$, the [trial inequality](BulkEdgeTrial.lean) reads

$$
\begin{aligned}
D[E_N-(N-2)e]\le{}&
\alpha^2D + 2Ct^2 - 2\alpha(1-\alpha)t\\
&+[D(1-\alpha)+4\alpha t^2-2\alpha t]g\\
&+16\alpha t^2\sqrt e-4t^2 e.
\end{aligned}
$$

For the table, the coefficient of $g$ is nonnegative and decreasing in $\alpha$. Use $g\le\sqrt{2e}$ and bound the quadratic in the first line by interpolation. Lean checks the table entries by rational arithmetic.

## Verification

With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/bulkedge/check.py
~~~

The checker rebuilds the required dependencies, audits 55 statements and replays 80 declarations in the seven new modules.
