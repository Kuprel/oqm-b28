# A finite-ring test for zero density

[Main theorem](SurfaceRing.lean) · [Open-chain witness](SurfaceWitness.lean) · [Identity](SurfaceCertificate.lean) · [Verification](check.py) · [Kernel replay](records/general/replay.log) · [Axioms](records/general/axioms.txt)

Let $E_N(\alpha)$ be the ground energy on a periodic ring with $N$ sites and $C_N(\alpha)$ the ground energy after deleting the cubic term that crosses the cut. Both charges include every linear term, and the Hamiltonian is one half the square of the charge. For every $\alpha\in[0,1/2]$ the following are equivalent.

1. The limiting energy density $e(\alpha)$ vanishes.
2. $C_N(\alpha)\le \alpha^2/2$ at every size $N\ge3$.
3. $E_N(\alpha)\le \alpha^2$ at every size $N\ge3$.

Consequently **one ring with energy strictly above $\alpha^2$ proves positive limiting density**. The criterion uses the physical Hamiltonian of [OQM B28](https://openquantumproblems.com/p/B28). It applies without any assumption about the number of transitions or any certificate for a particular coupling.

## Why the open chain suffices

Write $l=1-\alpha$ and $h=\alpha$. Let $Q$ be the charge of an open chain of length $N$ and $R$ its first cubic term with the coefficient $h$ removed. The witness on $N+2$ sites is $A=Z\otimes(Q-hR)\otimes I$. The extra two spins provide the two boundary anticommutation identities. With $\widetilde Q$ the charge on $N+2$ open sites, the [certificate](SurfaceCertificate.lean) gives a Hermitian $B$ on $N+1$ sites such that

$$
\frac{\widetilde Q A+A\widetilde Q}{2}+B\otimes I-I\otimes B
= I\otimes(Q^2-h^2 I)\otimes I .
$$

Use sites $0,\ldots,N+1$ on the enlarged chain. The first and last pairs in the following equation consist of two neighboring $X$ operators. Before adding the boundary correction, the half anticommutator minus the right side equals

$$
hl(Z_0-Z_1)+hl(X_N X_{N+1}-X_1 X_2)
+h^2(Z_{N-1} X_N X_{N+1}-Z_1 X_2 X_3).
$$

The [end calculations](SurfaceEnd.lean) give these terms. Each difference is a sum of one-step translation differences. The [translation proof](SurfaceMove.lean) combines them into one correction. The identity applies also at $N=3$.

If $2C_N>h^2$, the right side has strictly positive lower bound $2C_N-h^2$. Dividing $A$ and $B$ by this number gives the [local witness for positive density](../../Kitaev/Witness.lean). Thus at zero density, $C_N\le h^2/2$. The [ring comparison](../../Kitaev/SpinEstimate.lean) yields $E_N\le C_N+h^2/2\le h^2$. Conversely, dividing by $N$ and passing to the limit proves zero density.

## The two explicit couplings

On the interior of the parameter interval, the [finite energy](../../Kitaev/FiniteEnergy.lean) is strictly positive. The total energy and the energy per site therefore obey
$$
0<E_N(\alpha)\le \alpha^2,\qquad
0<E_N(\alpha)/N\le\alpha^2/N
$$
at any interior zero. These estimates improve the [boundary interpolation test](../neighborhood/CutPinRing.lean). The results for the first zero follow by monotonicity of the numerical ceiling $\alpha^2$ and do not require monotonicity of the ground energy.

| Certified zero | Total energy for $N\ge3$ | Energy per site for $N\ge503$ | Lean statement |
|---|---:|---:|---|
| $50000/106383$ | $<0.220899912$ | $<0.000439165$ | [Submitted point](SurfaceBelow.lean) |
| $100000/212943$ | $<0.220533$ | $<0.000438436$ | [Sharper point](SurfaceWindow.lean) |

The [source for the size estimates](SurfaceSizes.lean) checks the decimal comparisons using exact arithmetic. The two instances use the same theorem names and must be compiled separately.

## Verification

From the B28 root, first [build the pinned library](../../README.md#verify-the-proofs). The general proof needs no numerical witnesses.

~~~sh
nice -n 10 lake env python3 -B extensions/surface/check.py
~~~

For an explicit coupling, run the corresponding point proof with a retained work directory and supply that directory to the second command. Reuse previously compiled objects only from a trusted local run.

~~~sh
base=below
work=$(mktemp -d)
nice -n 10 lake env python3 -B "extensions/$base/check.py" --work "$work"
nice -n 10 lake env python3 -B extensions/surface/check.py --base "$base" --work "$work"
~~~

For the [sharper point](../certified/README.md) use `base=certified` in a separate run. See the [kernel replay](records/certified/replay.log) and [axiom checks](records/certified/axioms.txt).

The general proof replays 82 declaration types in seven modules with zero skipped entries. All 20 audited statements use only `propext`, `Classical.choice` and `Quot.sound`. The [submitted point replay](records/below/replay.log) adds three theorems to the general proof. The corresponding [axiom checks](records/below/axioms.txt) have the same dependencies.

