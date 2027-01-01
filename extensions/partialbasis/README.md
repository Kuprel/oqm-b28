# Testing the sign of a bond in a partial Walsh basis

[Transform on the left](PartialBasisLeft.lean) · [Junction](PartialBasisMatrix.lean) · [Rotation](PartialBasisAngle.lean) · [Common angle](PartialBasisSector.lean) · [Bond inequality](PartialBasisBond.lean) · [Transition theorem](PartialBasisTest.lean) · [Replay](records/replay.log)

The [weakened bond argument](../weakbond/README.md) shows that a second transition would require a negative expectation of a signed bond at an interior cut root. A partial Walsh transform turns that bond into a permutation. Lean proves that, for each candidate bond, it is enough to find one rotation of the junction bit that makes all transformed amplitudes nonnegative. The rotation may depend on the bond and the vector.

## A two-component test

Use $k=n+1+m$ free bits. The bond is $J_m=P_m X_{m+1}$, where $P_m$ is parity on the first $m$ bits and $X_k=I$. Split the coordinates into the first $m$ bits, the junction bit and the last $n$ bits. Use the [junction convention](../../Kitaev/Cut/Join.lean) in which the middle bit is the parity up through that bit. In these coordinates $J_m=L_m\otimes I\otimes T_n$, with parity $L_m$ on the left and first flip $T_n$ on the right.

Take the unnormalized Walsh transform on the left and apply the following matrix in the middle, leaving the right side unchanged.

$$
 H_s=\begin{pmatrix}1-s&1+s\\1+s&s-1\end{pmatrix}.
$$

For $s=0$ denote the transformed amplitudes at each pair of arm coordinates $i$ by $(q_i,r_i)$, in order of the junction bit. At general $s$ the pair becomes $(q_i-sr_i,r_i+sq_i)$. The new bond flips every bit on the left and applies $T_n$ on the right. All inner products acquire the same factor $2^{m+1}(1+s^2)$. Thus nonnegativity of both components for every $i$ implies $u^\top J_m u\ge0$. The proof also works for the mixed form if both vectors use the same $s$.

If every $q_i>0$, the following conditions are equivalent.

* There is a single $s$ that gives nonnegative components everywhere.
* For every pair $i,j$, one has $q_i q_j+r_i r_j\ge0$.

For the second implication choose $s$ to be the maximum of zero and $-\min_i r_i/q_i$. The [slope bounds](PartialBasisBond.lean) allow the check to be linear in the number of pairs of amplitudes. Bounds $-a q_i\le r_i\le b q_i$ with $a\ge0$ and $ab\le1$ suffice.

## Consequence for the bulk

On every sufficiently long cut, a return to positive bulk density would force some $0<m\le n$ and a positive unit vector in the kernel at an interior positive root, with $J_m$ minimizing the bond expectation. **Every** rotation above would have a negative component. In particular either some $q_i\le0$ or two pairs have strictly negative inner product.

The theorem `single` requires a successful rotation at the minimizing bonds at every interior root for arbitrarily large lengths. Proving that property remains open.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/partialbasis/check.py
~~~

The checker rebuilds the dependencies, audits 26 statements and replays 65 declarations across six new modules.
