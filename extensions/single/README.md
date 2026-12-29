# An exact energy formula from single occupations

[Energy identity](RingWeight.lean) · [Single-transition criterion](RingComparison.lean) · [Proof audit](RingSingleAudit.lean) · [Kernel replay](../../verification/lean438/RingSingle.log)

Let $N\ge3$ and $0<\alpha<1/2$. Use the physical periodic charge from [the paper](../../paper/kitaev-bound.tex) and take a ground vector $u$ with nonzero odd component. Occupied sites are the sites with $Z=+1$ in the paper's basis. Define

$$
r_N(\alpha)=\frac{\sum_{|x|=1}|u_x|}{\sum_{|x|\ \mathrm{odd}} |u_x|},\qquad
W_N(\alpha)=2^{N-1}r_N(\alpha)^2.
$$

Here $|x|$ counts occupied sites. Both sums use absolute amplitudes. Multiplying the vector by any nonzero scalar leaves the fraction unchanged. The exact ground energy of the ring satisfies

$$
2 E_N(\alpha)=(1-2\alpha)^2 W_N(\alpha).
$$

In particular, $r_N$ is independent of the chosen ground vector as long as its odd component is nonzero. The [formalization](RingComparison.lean) uses $n=N-3$ for indexing and fixes one singly occupied site as the reference. The [sign rule](../../Kitaev/PeriodicRows.lean) shows that nonzero amplitude anywhere in the odd sector implies nonzero amplitude at the reference site.

## The criterion

At each fixed interior coupling the density vanishes exactly when $W_N$ stays bounded. For the first zero $p>0$, the entire interval $[p,1/2]$ has zero density **if and only if** for every pair $0<\alpha<\beta<1/2$ there exists a constant $C\ge0$ independent of $N$ with

$$
W_N(\beta)\le C\bigl(1+W_N(\alpha)\bigr)\qquad(N\ge3).
$$

Indeed, the [finite-size estimate](../../Kitaev/Limit.lean) gives $|E_N-N e(\alpha)|\le9$. When $e(\alpha)>0$ the weight grows linearly, and any other fixed coupling has weight at most linear. When $e(\alpha)=0$ the displayed comparison transfers boundedness to $\beta$. The endpoint $1/2$ is known separately.

A sufficient stronger statement would be that $r_N$ is nonincreasing in $\alpha$ for every $N$. That would allow $C=1$. Neither the comparison itself nor this monotonicity is assumed as a theorem. The single-transition assertion remains open.

## Derivation

For this calculation write $x_i=1$ for an occupation, and put $\tau_i(x)=(-1)^{x_i}$. Conjugate by the alternating sign gauge of the paper. The physical charge $Q$ flips site $i$ with coefficient

$$
\bigl(1-\alpha-\alpha\tau_{i-1}(x)\bigr) p_i(x),\qquad
p_i(x)=\prod_{j<i}\tau_j(x).
$$

The predecessor is taken modulo $N$. In the Lean files the computational bit for an occupation is zero, so $\tau_i$ is written as $-z(x_i)$. Define $s_i(y)=\prod_{j\ge N-i}\tau_j(y)$ and

$$
F_{xy}=\mathbf{1}_{|x|\not\equiv |y|\ (2)}
(-1)^{\sum_{i+j\ge N}x_i y_j}.
$$

The [character identities](RingCharacter.lean) give the extra sign $s_i(y)$ upon flipping site $i$ in the row index. The [transform](RingTransform.lean) is symmetric and satisfies $F^2=2^{N-1}I$. For two different rows of equal parity some suffix signs differ. Pair columns by flipping both the corresponding site and site zero to cancel their inner product. The two parity classes have equal size.

To see that $Q$ and $F$ [commute](RingCommutation.lean), check symmetry of $QF$. For rows and columns of equal parity divide out the common character. The two sums left are

$$
(1-\alpha)\sum_{i=0}^{N-1} p_i(x)s_i(y)
-\alpha\sum_{i=0}^{N-1}p_i(x)s_{i+1}(y).
$$

The first sum is symmetric by $i\mapsto-i\pmod N$, the second by $i\mapsto N-1-i$. Complementing both products introduces the product of the two parities, which is one. The same observation handles the wrap in the shifted sum.

Take the strictly positive odd ground vector in this gauge. Both $Qu$ and $Fu$ lie on the same even ground line by the [finite doublet theorem](../../Kitaev/PeriodicDoublet.lean). At the vacuum their entries are $(1-2\alpha)\sum_{|x|=1}u_x$ and $\sum_{|x|\ \mathrm{odd}}u_x$. This gives $Qu=(1-2\alpha) r_N Fu$. Apply $Q$ again and use commutation, $Q^2=2H$ and the formula for $F^2$.

## Reproduce the proof

From the B28 root use the pinned Lean toolchain and Mathlib.

```sh
nice -n 19 lake build Kitaev.PeriodicDoublet
nice -n 19 lake env python3 -B extensions/single/check.py
```

The script rebuilds all five modules in a temporary directory, audits the indicated statements and invokes the project's kernel replay on each module. The formula and the equivalence require no external numerical inequalities.
