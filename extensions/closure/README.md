# A variational test on one physical ring

[Optimized bound](ClosureBound.lean) · [Energy test](ClosureSizes.lean) · [Two congruences](ClosureTrial.lean) · [Verification](check.py) · [Replay](records/general/replay.log) · [Axioms](records/general/axioms.txt)

Write $E_N(\alpha)$ for the total ground energy of the physical periodic chain in [OQM B28](https://openquantumproblems.com/p/B28), with Hamiltonian one half the square of the charge. Define

$$
G(\alpha)=\frac{\alpha}{2}\left(3\alpha-\sqrt{\alpha^2+(1-\alpha)^2}\right).
$$

For any $\alpha\in[0,1/2]$ the limiting energy density is zero **if and only if** $E_N(\alpha)\le G(\alpha)$ at every $N\ge3$. Thus one ring with $E_N(\alpha)>G(\alpha)$ proves strictly positive density. This tightens the [earlier test](../surface/README.md) because $G(\alpha)<\alpha^2$ for $0<\alpha\le1/2$.

## Two trial operators

Use sites $0,\ldots,N-1$. Write $h=\alpha$, $l=1-\alpha$, $P_j=\prod_{i<j}Z_i$, $U_j=P_j X_j$ and $V_j=P_j X_{j+1}$ for $j<N-1$. Let $Q=l\sum_j U_j+h\sum_{j<N-1}V_j$ be the open charge. Restoring the ring adds $hR$ where $R=X_0Z_{N-1}$. Let $F=QR+RQ$ and $E=E_N(\alpha)$.

The final $Y$ Majorana anticommutes with $Q$ and commutes with $R$. Hence [both signs](ClosureLink.lean) satisfy $(Q\pm hR)^2\ge2E I$. For a Hermitian involution $S$, conjugate these inequalities by $I\mp tS$ respectively, with $t$ real, and average. This gives

$$
0\le (1+t^2)\big[Q^2+(h^2-2E)I\big]+t^2 D_S-ht M_S,
\qquad D_S=S Q^2 S-Q^2,\quad M_S=FS+SF .
$$

Write $B_j=X_jX_{j+1}$ and $T_j=Z_jX_{j+1}X_{j+2}$. For the two choices $S_1=R U_0$ and $S_2=R U_{N-1}$, the [linear](ClosureMix.lean) and [quadratic](ClosureCost.lean) terms are

$$
\begin{aligned}
M_{S_1}&=4(lI+h B_0), & D_{S_1}&=-4h(l B_{N-2}+h T_{N-3}),\\
M_{S_2}&=4(lI+h Z_{N-2}), & D_{S_2}&=-4h(l Z_0+h T_0).
\end{aligned}
$$

## Eliminating the end terms

Write $X\sim 0$ if $I\otimes X\otimes I$ is half the anticommutator of the open charge on $N+2$ sites with an admissible operator, plus a telescoping difference. [Linear combinations](ClosureCancel.lean) preserve this property. At zero density, if $X\sim 0$ and $X+v I\ge0$, then $v\ge0$. Otherwise the identity would give a [local witness for positive density](../surface/SurfaceWitness.lean).

The [open-charge identity](../surface/SurfaceCertificate.lean) gives $Q^2-h^2 I\sim0$. Testing with a padded $U_0$ and $V_0$ gives [two more identities](ClosureShift.lean),

$$
\begin{aligned}
lI+h(B_0+Z_{N-2})&\sim 0,\\
hI+l(Z_0+B_{N-2})+h(T_0+T_{N-3})&\sim 0.
\end{aligned}
$$

Add the two matrix inequalities. These identities replace $M_{S_1}+M_{S_2}$ by $4lI$ and $D_{S_1}+D_{S_2}$ by $4h^2 I$. The scalar inequality becomes

$$
(1+t^2)(E-h^2)\le h^2t^2-hlt .
$$

Taking $t=(\sqrt{h^2+l^2}-h)/l$ yields the stated $E\le G(h)$. Conversely, a uniform total energy bound gives zero density on dividing by $N$ and passing to the limit. This proof works unchanged at $N=3$, where the two triples coincide. It assumes neither a spectral gap nor any monotonicity in the coupling.

## Exact rational comparisons

Choosing $t=9/20$ already gives $481 E\le \alpha(742\alpha-180)$. The [numerical corollaries](ClosureSizes.lean) use this rational inequality and the [strict positivity of finite energies](../../Kitaev/FiniteEnergy.lean). Both columns also hold at the first zero, since the same upper estimates apply at any positive zero no larger than the given coupling.

| Certified zero | Total energy for $N\ge3$ | Energy per site for $N\ge503$ | Lean statement |
|---|---:|---:|---|
| $50000/106383$ | $<0.16488098$ | $<0.00032779519$ | [Submitted point](ClosureBelow.lean) |
| $100000/212943$ | $<0.164460919$ | $<0.00032696008$ | [Sharper point](ClosureWindow.lean) |

The two instances use the same theorem names and must be compiled separately.

## Verification

From the B28 root, first [build the pinned library](../../README.md#verify-the-proofs). The general proof includes the six required [surface modules](../surface/README.md) and needs no numerical witnesses.

~~~sh
nice -n 10 lake env python3 -B extensions/closure/check.py
~~~

For an explicit coupling, run the corresponding point proof with a retained work directory and supply that directory to the second command. Reuse previously compiled objects only from a trusted local run.

~~~sh
base=below
work=$(mktemp -d)
nice -n 10 lake env python3 -B "extensions/$base/check.py" --work "$work"
nice -n 10 lake env python3 -B extensions/closure/check.py --base "$base" --work "$work"
~~~

For the [sharper point](../certified/README.md) use `base=certified` in a separate run. See the [kernel replay](records/certified/replay.log) and [axiom checks](records/certified/axioms.txt).

The general proof replays 159 declaration types in fourteen modules with zero skipped entries. All 28 audited statements use only `propext`, `Classical.choice` and `Quot.sound`. The [submitted point replay](records/below/replay.log) adds three theorems to the general proof. The corresponding [axiom checks](records/below/axioms.txt) have the same dependencies.

