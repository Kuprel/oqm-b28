# From integer rows to the periodic energy comparison

[Flip formulas](GreenRowsWalk.lean) · [Grouping configurations](GreenRowsLabels.lean) · [Polynomial recurrence](GreenRowsSeries.lean) · [Comparison](GreenRowsCompare.lean) · [Limit](GreenRowsLimit.lean) · [Replay](records/replay.log)

The [earlier calculation](../green/README.md) used matrices on rotation orbits. This Lean proof connects the finite checks to the Hamiltonian. It works for **any partition with consistent rows**. The inputs do not need to include a ground state, a proof of translation symmetry, weights for the classes or a determinant identity.

## Rows to check

Use $N=n+3$ and the configurations with odd occupation. Give each configuration $x$ a label $l(x)$ in a finite set, using every label. Write $x_i=1$ for occupation (bit zero in Lean), $T_i$ for the flip of the two sites after $i$ and $[\,\cdot\,]$ for an indicator. Check, for every $x$ and every label $j$,

$$
\begin{aligned}
 Z_{l(x),j}&=N\sum_i x_i\big([l(x)=j]-[l(T_i x)=j]\big),\\
 V_{l(x),j}&=\sum_i\big(2x_i[l(x)=j]-[l(T_i x)=j]\big).
\end{aligned}
$$

For $y=N(1-2\alpha)/(2\alpha)$ the reduced matrix is $B(y)=Z+yV+y^2 I$. If $L$ copies a vector to all configurations with the corresponding label, then the scaled physical matrix $A$ satisfies $AL=LB(y)$. The [walk proof](GreenRowsWalk.lean) gives $A$ a strictly positive eigenvector $u$ at $\lambda=N E_N(\alpha)/(2\alpha^2)$. Since $A$ is symmetric, $L^\top u$ is a strictly positive eigenvector of $B(y)^\top$ at the same eigenvalue.

## Coefficients to check

Choose $m\ge2$, scalar coefficients $P_i$ and entrywise nonnegative matrices $C_i$ for $0\le i\le m$. Take $C_{-2}=C_{-1}=C_{m-1}=C_m=0$. Require $P_0=P_1=0$, $P_i>0$ for $2\le i\le m$, and

$$
 Z C_i+V C_{i-1}+C_{i-2}=P_i I,\qquad
 C_{i+1}P_i\le C_i P_{i+1}.
$$

The inequality is entrywise for $0\le i<m$. These checks give $B(y)G(y)=I$ for $G(y)=(\sum_i C_i y^i)/(\sum_i P_i y^i)$. The [ratio lemma](../green/GreenRatio.lean) makes every entry of $G$ nonincreasing in $y>0$.

## Consequence

The transpose of $G$ has a strictly positive eigenvector at $1/\lambda$. Comparing two such vectors at a coordinate of maximum ratio gives, simultaneously for all $0<\alpha<\beta<1/2$,

$$
 \alpha^2 E_N(\beta)\le \beta^2 E_N(\alpha).
$$

[Unbounded.single](GreenRowsLimit.lean) shows that certificates at arbitrarily large sizes suffice for the single transition. [Lean now rules out the hypothesis](../rowslimit/README.md) for these certificates, even allowing arbitrary consistent partitions. The [checks through 16 sites](../green/verification.log) are external integer calculations. The theorems here prove the implication from the listed conditions.

## Reproduce

From the B28 directory with the pinned Lean toolchain,

```sh
lake build Kitaev.PeriodicDoublet
nice -n 10 lake env python3 -B extensions/greenrows/check.py
```

The [checker](check.py) builds the prerequisites, audits [23 statements](GreenRowsAudit.lean) and replays 81 declarations across five modules.
