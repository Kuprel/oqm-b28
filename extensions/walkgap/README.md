# A finite-time bound on singleton returns

[Main theorem](WalkGapBound.lean) · [Gap transfer](WalkGapEnergy.lean) · [Moment estimate](WalkGapMoment.lean) · [Replay](records/replay.log)

Take the [marked walk](../survival/README.md) on odd configurations of a ring of $N>512$ sites. Write $d_{\ell,i}$ for the number of paths of length $\ell$ having one occupied site at each endpoint and $i$ marked steps. The endpoint sites can differ. Set

$$
 D_\ell(s)=\sum_{i=0}^\ell \frac{d_{\ell,i}}{N^{\ell+1}}s^i.
$$

Theorem `moment_counts` proves, simultaneously for all $k\le 100N^2$ and $0\le s\le 1/(1998N)$,

$$
 \sum_{\ell=0}^{k-1}(\ell+1)D_\ell(s)\le 995N^2.
$$

For $s=0$, $D_\ell(0)$ is a probability of return to a single occupied site. For $s>0$, a path with $i$ marked steps receives an extra factor $s^i$. A bound on the whole weighted sum lets us estimate many neighboring-count differences at once.

## The gap in the real walk coordinates

Let $K_s$ be the step matrix before dividing by $N$. Let $q$ be the indicator of the singly occupied configurations, $M=2^{N-1}$ the number of odd configurations and $S(v)=\sum_u v_u$. The [ordinary walk estimate](WalkGapEnergy.lean) is

$$
 v^\top K_0v\le N\|v\|^2-
 \frac1{30}\left(\|v\|^2-\frac{S(v)^2}M\right).
$$

This uses the [ring gap](../../Kitaev/Half/Normalization.lean) at $\alpha=1/2$. Its ground projection has trace two. It fixes both the empty state and the signed constant state on the odd configurations. These states are orthogonal, so their two normalized [outer products](WalkGapSpan.lean) sum to the [full projection](WalkGapVacua.lean). In odd real coordinates the Hamiltonian is $(NI-K_0)/2$. This gives the factor $1/30$ and identifies the contribution from the constant state exactly.

## A truncated sum of powers

Use $u_i=(K_s/N)^i q$ and $v=\sum_{i<k}u_i$. Symmetry gives $u_i^\top u_j=N D_{i+j}(s)$. Keeping just the pairs with $i+j<k$ proves

$$
 N\sum_{\ell<k}(\ell+1)D_\ell(s)\le\|v\|^2.
$$

Three bounds control the right hand side.

* The symmetric difference $K_s-K_0$ is entrywise nonnegative and has [row sums](WalkGapRows.lean) at most $3sN$. Its quadratic form is at most $3sN\|v\|^2$.
* The [exact recursion](WalkGapIterate.lean) $K_s v=N(v-q+u_k)$ and positivity give $N(\|v\|^2-v^\top q)\le v^\top K_s v$.
* The row bound also gives $0\le S(v)\le kN(1+3s)^k$. The [volume estimate](WalkGapVolume.lean) uses $(1+3s)^{100N}\le6/5$ and $20000N^3(3/2)^N\le2^N$ to obtain $S(v)^2/M\le N^3$.

Combining the three bounds with the gap yields $2\|v\|^2\le 63N v^\top q+(21/10)N^3$. Since $\|q\|^2=N$, expanding $\|v-(63/2)Nq\|^2\ge0$ now gives [the estimate](WalkGapCost.lean) $\|v\|^2\le995N^3$.

## Verification

The namespace is `Theory.KitaevPauli.Ring.WalkGap` and the Lean size parameter is $n=N-3$. The [audit](WalkGapAudit.lean) checks 49 statements. Independent kernel replay checked 736 declaration types in 54 modules, including 45 prerequisites. The base library supplies the half-coupling gap.

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/walkgap/check.py
~~~
