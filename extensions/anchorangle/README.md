# A vacuum rotation at each bond

[Duality](AnchorAngleDual.lean) · [Reflection](AnchorAngleSwap.lean) · [Amplitudes](AnchorAnglePair.lean) · [Signs](AnchorAngleSign.lean) · [Rotation](AnchorAngleRotate.lean) · [Bond](AnchorAnglePositive.lean) · [Walsh rows](AnchorAngleRows.lean) · [Quadratic form](AnchorAngleRaw.lean) · [Kernel](AnchorAngleLine.lean) · [Bulk criterion](AnchorAngleTest.lean) · [Replay](records/replay.log)

The [partial Walsh test](../partialbasis/README.md) allows the angle at a bond to depend on every amplitude. Here we choose the angle from just the two amplitudes with both arm labels empty. Reflection lets us use a single formula in both orientations.

## The sign to check

Write $k=n+1+m$ for the number of free bits. Take a positive unit kernel vector $u$ for $D_k(t)$ at an interior positive root. For each pair $z$ of arm labels, write $(q_z,r_z)$ for the two unnormalized amplitudes of the [partial transform at zero angle](../partialbasis/PartialBasisAngle.lean). Subscript $0$ denotes the two empty arm labels.

$$
   F_z(u)= r_0 q_z+q_0 r_z.
$$

Suppose that at arbitrarily large $k$ we have $F_z(u)\ge0$ for **all** such roots, all $m,n>0$ and all $z$. Then the bulk density vanishes from its first zero through $1/2$. The condition is sufficient. This argument does not establish the signs at unbounded lengths.

## Why one sign per orientation suffices

Keep the middle bit untransformed for the moment and apply the normalized duality matrix $W_m$ on the left. The middle bit in [junction coordinates](../../Kitaev/Cut/Join.lean) records parity through that bit. Write the resulting pair of amplitudes as $(a_z,b_z)$. Up to a relabeling of the left Walsh rows fixing the vacuum row, the two entries are $2^{-m/2}(q_z+r_z)/2$ and $2^{-m/2}(q_z-r_z)/2$. Thus the test amounts to

$$
   a_0 a_z-b_0 b_z\ge0.
$$

The orthogonal transformation in `turn` exchanges the arms and intertwines the two signed charges. In the new left basis it sends the pair to $((a_z+b_z)/\sqrt{2},(a_z-b_z)/\sqrt{2})$. The reflected kernel vector is a scalar multiple of the positive unit vector since the square is irreducible with nonpositive off-diagonal entries. The inequality is homogeneous of degree two, so it holds for this reflected vector as well. Substitution gives

$$
   a_0 b_z+b_0 a_z\ge0.
$$

Together the two expressions are exactly the components obtained by multiplying the junction pair by $\left(\begin{smallmatrix}a_0&-b_0\\b_0&a_0\end{smallmatrix}\right)$. Both vacuum entries are positive. The change of basis scales inner products by $a_0^2+b_0^2$ and maps the signed bond to a matrix with nonnegative entries. This proves that the original bond has nonnegative expectation.

If the zero set were disconnected, [the weakened bond theorem](../weakbond/README.md) would force a strictly negative bond expectation at some interior root on every sufficiently long cut. Hence at least one orientation at each such length must have a negative $F_z$.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/anchorangle/check.py
~~~

The checker rebuilds dependencies, audits 40 statements and replays 71 declarations across ten new modules.
