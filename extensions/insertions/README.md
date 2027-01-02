# Separating marked and ordinary returns

[Matrix forms](InsertionsForm.lean) · [Marked moves](InsertionsRows.lean) · [First mark](InsertionsPowers.lean) · [Visits](InsertionsVisits.lean) · [Comparison](InsertionsFirst.lean) · [Moments](InsertionsBudget.lean) · [Lower bound](InsertionsMass.lean) · [Theorems](InsertionsPolynomial.lean) · [Replay](records/replay.log)

For $N=n+3$ sites write $D_m(X,Y)$ for the [two-variable polynomial](../duo/README.md) counting walks from singletons to singletons. Normalize by the $N$ choices of starting point and the $N$ choices of a site at each step.

$$
 d_m(s)=D_m(s,s)/N^{m+1},\qquad S_k=\sum_{m<k}d_m(0).
$$

Lean proves the following bounds when $N\ge259$ and $0\le k\le N^2$.

* The [first moment](InsertionsPolynomial.lean) satisfies $\sum_{m<k}(m+1)d_m(0)\le4001N^2$.
* The [mass](InsertionsMass.lean) satisfies $S_k\le200N+1$, and $S_k\ge(N+1)/2$ if $k\ge N$.
* If $0\le s$ and $12ks\le1$, [marked_returns](InsertionsPolynomial.lean) gives
  $$\sum_{m<k}\big(d_m(s)-d_m(0)\big)\le18005sN^2.$$

In particular, at $k=N^2$ and $s=1/(12k)$ all returns with at least one mark together have weight at most $18005/12$. The weight of the unmarked returns grows at least linearly in $N$.

## Proof

Let $A$ denote the stochastic ordinary step and $J$ the sum of the two marked steps, including their common weight $s$ and the same division by $N$. Both matrices are symmetric and have nonnegative entries. Each row of $J$ sums to at most $3s$. Let $q$ be the singleton indicator and put

$$
 U=\sum_{i<k}(A+J)^i q,\qquad V=\sum_{i<k}A^i q,\qquad F=\sum_{i<k} A^i J.
$$

Split at the first mark, allowing up to $k-1$ steps on each side. This gives $U-V\le F U$ entrywise. Every row and column sum of $F$ is at most $3ks$. For any matrix $T$ with nonnegative entries and row and column sums bounded by $c$, summing $2x_i y_j\le x_i^2+y_j^2$ with weights $T_{ij}$ gives

$$
 2x^\top T y\le c(\|x\|^2+\|y\|^2).
$$

Apply this to $U^\top F U$ and use $2U^\top V\le\|U\|^2+\|V\|^2$. When $12ks\le1$ this yields $\|U\|^2\le2\|V\|^2$. Since $q^\top F=V^\top J$,

$$
 q^\top(U-V)\le V^\top J U\le(9s/2)\|V\|^2.
$$

The [ordinary walk estimate](../escape/README.md) gives $\|V\|^2\le4001N^3$. Division by $N$ proves the marked bound. The first moment uses just the terms with $i+j<k$ in the double sum for $\|V\|^2$. The mass lower bound uses [walks that remain singletons](../firsthit/README.md) and $(1-1/N)^m\ge1-m/N$.

The weight restriction in the marked estimate depends on length. It does not include the full interval of weights needed for the single-transition problem.

## Verification

The [audit](InsertionsAudit.lean) checks 46 statements. The [kernel replay](records/replay.log) verifies 67 declarations in eight new modules. With the base Lean library built, run from the project root

~~~sh
nice -n 10 lake env python3 -B extensions/insertions/check.py
~~~
