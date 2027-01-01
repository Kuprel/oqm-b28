# Neighboring flips and a necessary condition for a second transition

[Identity](LocalFlipIdentity.lean) · [Local products](LocalFlipSlices.lean) · [Transition test](LocalFlipTransition.lean) · [Error bound](LocalFlipTransfer.lean) · [Integer checks](verified.log)

Lean proves that **a return to positive energy density forces a negative local sum at every sufficiently large cut**. The sum uses only the four choices of two neighboring bits, with an alternating sign from the prefix. The question left by this reduction is whether the sums are nonnegative at unbounded sizes.

## The local sum

For a vector $u$ on $n$ free bits, choose a position $0\le j<n-1$ and fix the suffix $x$ after positions $j,j+1$. Sum over all $j$-bit prefixes $b$, writing $|b|$ for the number of occupied bits. Define

$$
L_j(x)=2\sum_b(-1)^{|b|}
[u(b00x)-u(b11x)] [u(b01x)-u(b10x)].
$$

For $j=n-1$ there is only one suffix, the empty string, and

$$
L_{n-1}=\sum_b(-1)^{|b|}[u(b0)-u(b1)]^2.
$$

The [slice function](LocalFlipSlices.lean) uses $k=n-j-1$ and $j$ as its two size arguments. The suffix has length $\max(k-1,0)$.

## Why it matters

Let $P_j$ be the parity sign of the first $j$ bits and $X_j$ flip bit $j$, with $X_n=I$. Put $F_0=\langle u,X_0u\rangle$. For the derivative $G$ of the signed cut $D_t$ and a positive unit vector satisfying $D_tu=su$, the [telescoping identity](LocalFlipIdentity.lean) gives

$$
t\langle u,Gu\rangle
=s+F_0+\sum_{j=0}^{n-1}\sum_x L_j(x).
$$

Indeed the sum over $x$ is $\langle u,P_j(X_{j+1}-X_j)u\rangle$. At a positive determinant root we take $s=0$, and $F_0>0$. Nonnegativity of the total therefore suffices for a positive derivative pairing. The [deficit bound](LocalFlipTransition.lean) also shows that a nonpositive pairing forces at least one of the sums over $x$ to be at most $-F_0/n$.

The theorem `single_of_slices` only needs the inequalities for the positive unit kernel vectors of roots strictly between the smallest and largest positive roots, at arbitrarily large sizes. Its contrapositive `failure` supplies the obstruction at every sufficiently large size if there is a return to positive density.

## Exact numerical test on finite cuts

The [integer program](signs.py) uses the [three-vector certificates](../cutdata/README.md) at the actual positive roots, including the extreme roots. It checks all 1,048,574 choices of position and suffix for $2\le n\le20$. The finite inequalities below are external computations. Lean proves the identities and the [transfer to the exact vector](LocalFlipTransfer.lean) under the checked inequalities.

After positive rescaling, the kernel vector lies in $[w-z,w+z]$ coordinatewise. For the two differences $a,b$ evaluated at $w$, let $c,d$ be the sums of the corresponding two entries of $z$. The error in their product is bounded by $|a|d+|b|c+cd$. The single-bit formula uses the same difference twice. In each local sum, let $S$ be the signed sum of products, $A$ the sum of their absolute values, and $E$ the sum of the error bounds. Common positive factors cancel. The test requires $S>E$.

The column `flips` is the minimum of $\lfloor10^9(S-E)/(A+E)\rfloor$ over the slices at that size. It is 658,556,632 at 20 bits. The separate `occupied` column runs the same calculation with products $u(b10x)u(b11x)$ and $u(b1)^2$ for the last bit. This second statistic is supplementary and is not required by the transition theorem.

## Reproduction

From the B28 directory with the pinned toolchain,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutlocal/check.py
```

This audits [26 statements](LocalFlipAudit.lean) and replays 99 declarations in five modules. To reproduce the independent integer check in Bash, use the recorded binary certificates. The program checks the SHA-256 digests against the [reference log](../cutdata/verification.log).

```sh
dest=$(mktemp -d)
cp extensions/cutseq/cut{2..16}.bin "$dest/"
cp extensions/cutfast/cut{17,18}.bin "$dest/"
for n in 19 20
do
  cat extensions/cutgrid/cut"$n"-{w,y,z}.bin > "$dest/cut$n.bin"
done
nice -n 10 python3 -B extensions/cutdata/verify.py "$dest" {2..20}
nice -n 10 python3 -B extensions/cutlocal/signs.py "$dest" {2..20}
```
