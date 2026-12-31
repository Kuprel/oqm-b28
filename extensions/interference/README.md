# A joint boundary test for the periodic Kitaev chain

[Main theorem](CrossBound.lean) · [Comparison](CrossCompare.lean) · [Finite-size estimates](CrossSizes.lean) · [Verifier](check.py) · [Kernel replay](records/general/replay.log) · [Axioms](records/general/axioms.txt)

Let $E_N(h)$ denote the ground energy of the physical periodic chain in [OQM B28](https://openquantumproblems.com/p/B28), normalized as half the square of its supercharge. For $0\le h\le1/2$ write $l=1-h$ and define

$$
A=h^2+(1-3h)^2,\qquad
J(h)=h^2+\frac{A-\sqrt{A^2+2h^2 l^2}}{2}.
$$

If the limiting density vanishes then $E_N(h)\le J(h)$ **on every ring of at least four sites**. A violation on one ring proves positive density. Conversely, the inequality on any unbounded set of sizes suffices for zero density. On $[1/4,1/2]$, $J(h)$ is [strictly smaller](CrossCompare.lean) than the [separate trial estimate](../closure/README.md), which still covers three sites. The argument makes no assumption about the number of transitions.

## Taking the sum before squaring

On sites $0,\ldots,N-1$ set $P_j=\prod_{i<j}Z_i$, $U_j=P_jX_j$ and $V_j=P_jX_{j+1}$, with the latter defined through $N-2$. Use the open charge $Q=l\sum U_j+h\sum V_j$ and the closing term $hR=hX_0Z_{N-1}$. Write $H=Q^2$, $a=U_0$, $b=U_{N-1}$, $B_j=X_jX_{j+1}$, $T_j=Z_j B_{j+1}$, $X=B_0$ and $Y=Z_{N-2}$. The [two signs](../closure/ClosureLink.lean) obey $(Q\pm hR)^2\ge2E_N(h)I$.

The Hermitian trial matrix $S=Ra+Rb$ satisfies $S^2=2I$. Conjugating the two bounds by $I\mp tS$ and averaging gives the [joint inequality](CrossJoint.lean)

$$
\begin{aligned}
0\le{}&(1+2t^2)[H+(h^2-2E_N)I]\\
 &-4ht^2[l(B_{N-2}+Z_0)+h(T_{N-3}+T_0)]\\
 &+t^2 C-4ht[2lI+h(X+Y)] ,
\end{aligned}
$$

where $C=-bHa-aHb$ is the [mixed term](CrossAlgebra.lean). It comes from the two orders of the product of the corrections. The separate trials omit this term.

## Controlling the mixed term

The [odd Hermitian matrix](CrossWitness.lean) $W=(I+X)b+(I+Y)a$ gives the identity

$$
2h\{Q,W\}=C+4hl(2I+X+Y)+4h^2(X+Y+2XY).
$$

Adjoin one site at each end. The enlarged open charge is $Q_+$ and the padded witness is $W_+=Z_{-1}W$. Write the inside operators with implicit identity factors on the extra sites. The [exact remainder](CrossControl.lean) is

$$
\begin{aligned}
2h\{Q_+,W_+\}-C-4h(1-3h)(2I+X+Y)
=4h^2\big[&2(I+X)(I+Y)\\
 &+(I+Z_{-1})(I+Y)\\
 &+(I+X)(I+X_{N-1}X_N)\big].
\end{aligned}
$$

Each product is [positive semidefinite](CrossPositive.lean) because its two factors are twice commuting orthogonal projections. The condition $N\ge4$ ensures that $X$ and $Y$ have disjoint supports.

## From operators to energy

The [cancellation rule](../closure/ClosureCancel.lean) allows linear combinations of local anticommutators and translated differences. At zero density, if adding a scalar multiple of the identity to such a combination makes it positive semidefinite, the scalar is nonnegative. A negative scalar would supply a positive-density witness. The [elimination step](CrossEliminate.lean) adds the nonnegative remainder above with weight $t^2$ and cancels its anticommutator together with the [three known terms](../closure/README.md#eliminating-the-end-terms)

$$
H-h^2I,\qquad lI+h(X+Y),\qquad
hI+l(Z_0+B_{N-2})+h(T_0+T_{N-3}).
$$

The remaining scalar inequality is

$$
(1+2t^2)(E_N-h^2)\le 2At^2-2hlt.
$$

Take $t=hl/(A+\sqrt{A^2+2h^2l^2})$ to obtain $J(h)$. The denominator is strictly positive on the full parameter interval. Conversely, a uniform total energy bound along unbounded sizes gives zero density by the finite-volume error estimate.

## Exact rational comparisons

Using $t=0.27259595$ in the first row and $t=0.27326745$ in the second gives a convex quadratic in $h$ after clearing a positive denominator. Checking its two endpoint values proves the same estimate at every zero up to the indicated coupling, including the first zero. Lean verifies the [interpolation and arithmetic](CrossSizes.lean) over the reals with exact rational constants. The total energy is strictly positive at these couplings for every finite size considered here.

| Zero of the density | Total energy for $N\ge4$ | Energy per site for $N\ge503$ | Lean statement |
|---|---:|---:|---|
| $50000/106383$ | $<0.1529962621$ | $<0.0003041675191$ | [Submitted coupling](CrossBelow.lean) |
| $100000/212943$ | $<0.152468363$ | $<0.000303118018$ | [Sharper point](CrossWindow.lean) |

The two instances use the same theorem names and must be compiled separately.

## Verification

From the B28 root, first [build the pinned library](../../README.md#verify-the-proofs). The general proof includes the six required [surface modules](../surface/README.md) and the eight [earlier trial modules](../closure/README.md). It needs no numerical witnesses.

~~~sh
nice -n 10 lake env python3 -B extensions/interference/check.py
~~~

For an explicit coupling, run the corresponding point proof with a retained work directory and supply that directory to the second command. Reuse previously compiled objects only from a trusted local run.

~~~sh
base=below
work=$(mktemp -d)
nice -n 10 lake env python3 -B "extensions/$base/check.py" --work "$work"
nice -n 10 lake env python3 -B extensions/interference/check.py --base "$base" --work "$work"
~~~

For the [sharper point](../certified/README.md) use `base=certified` in a separate run. See the [kernel replay](records/certified/replay.log) and [axiom checks](records/certified/axioms.txt).

The general proof replays 248 declaration types in 25 modules with zero skipped entries. All 30 audited statements use only `propext`, `Classical.choice` and `Quot.sound`. The [submitted point replay](records/below/replay.log) adds three theorems to the general proof. The corresponding [axiom checks](records/below/axioms.txt) have the same dependencies.

