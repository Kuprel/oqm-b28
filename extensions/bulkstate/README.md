# A two-site condition in a translation-invariant minimizing state

[State](BulkState.lean) · [Finite sums](BulkReading.lean) · [Common limit](BulkLimit.lean) · [Invariance](BulkShift.lean) · [Energy](BulkEnergy.lean) · [Local charges](BulkWard.lean) · [Field](BulkField.lean) · [Increase](BulkRise.lean) · [Interval](BulkDrop.lean) · [Criterion](BulkCriterion.lean) · [Replay](records/replay.log)

Let $e(\alpha)$ be the limiting ground energy per site of the periodic Kitaev chain and let $p$ be its first zero on $[0,1/2]$. Use the signs of the [open Pauli charge](../../Kitaev/Block.lean). Write $\phi_\alpha$ for the average constructed below and put

$$
g(\alpha)=1-\alpha+\alpha\,\phi_\alpha(Z_0+X_0 X_1).
$$

This uses two sites. There is no derivative of $e$ in the definition.

## The remaining inequality

Choose **any** $K\ge 0$ and $r>0$. Lean proves the equivalence

$$
\begin{aligned}
e(x)=0\text{ throughout }[p,1/2]\quad\Longleftrightarrow\quad
&g(q)\ge -K e(q)\log(1/e(q))\\
&\text{for every rational }p<q<1/2\text{ with }0<e(q)<r .
\end{aligned}
$$

The right-hand condition is open. The uniform estimate proved here is $|g|\le\sqrt{2e}$. It gives $g=0$ at a zero and is too weak near zero to prove the condition.

The [interval theorem](BulkCriterion.lean) is stronger than the reverse implication. If $a>0$, $e(a)=0$ and $e(b)>0$ for $a<b\le 1/2$, there are $a<u<v\le b$ such that at **every real** $y\in(u,v)$ one has $0<e(y)<r$ and $g(y)<-K e(y)\log(1/e(y))$.

## How the state is selected

In a ground vector of the open charge squared on $w+1$ sites, sum the expectations of all translates of a local matrix that fit. Divide by $w+1$. Take a single ultrafilter refining the filter of sufficiently large lengths, the same one for all local matrices. The [end estimates](BulkShift.lean) prove translation invariance and consistency under adding an identity at either end. No ordinary convergence or uniqueness of a limiting state is assumed.

Put $P=Z_0+X_0X_1$ and $T=Z_0X_1X_2$. The [energy identity](BulkEnergy.lean) and [variational comparison](BulkField.lean) give, for $0\le\alpha,\beta\le 1/2$,

$$
2e(\beta)\le (1-\beta)^2+\beta^2+2\beta(1-\beta)\phi_\alpha(P)+2\beta^2\phi_\alpha(T)
$$

with equality at $\beta=\alpha$. Varying the linear coefficient with the cubic one fixed gives $g^2\le2e$.

For any admissible local odd matrix $A$, let $S_d$ be the sum of $d+1$ translates with the preceding parity strings. If $\phi_\alpha(S_d^2)\le (d+1)c+b$ for all $d$, with $c\ge 0$, the [local estimate](BulkWard.lean) is

$$
\phi_\alpha(\{Q,A\})^2\le 8 e(\alpha)c .
$$

Here $Q$ is the open charge on the support used for the admissibility conditions. The bound follows by expanding the square of the long charge minus $t S_d$ for each real $t$. The proof supplies a choice of $c$ for every admissible $A$.

## Why the logarithm appears

For $0<y<x\le1/2$ the same variational comparison gives

$$
2 y^2 [e(x)-e(y)]\le (x-y)[2(x+y)e(y)-2x g(y)+x-y].
$$

Starting at the zero $a$, stop at the first point where the density reaches $\min(r,e(b))$. Maximize $e(x)^{\exp(Mx)}$ up to this point with $M=(K+7)/a^2$. The maximum is positive. Immediately to the left of a maximizer, [taking logarithms](BulkRise.lean) gives

$$
e(x)-e(y)\ge (M/2)(x-y)e(y)\log(1/e(y)).
$$

Choose the interval short enough that $x-y<e(y)$. Substitution forces the strict negative field bound throughout that interval, without a continuity assumption on the field.

## Verification

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/bulkstate/check.py
~~~

The checker rebuilds the required surface and tilt lemmas, audits 70 statements and replays 157 declarations in 11 new modules.
