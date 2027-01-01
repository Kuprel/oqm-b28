# Grouping the rows cannot restore Green matrix order

[Quantitative comparison](RowsLimitCompare.lean) · [Main theorem](RowsLimitFinal.lean) · [Occupation count](RowsLimitLabel.lean) · [Lift to the ring](RowsLimitLift.lean) · [Audit](RowsLimitAudit.lean) · [Replay](records/replay.log)

For every $N\ge10^{130}$ and **every partition satisfying the two [row identities](../greenrows/GreenRowsLabels.lean)**, consider the two reduced matrices

$$
 B(a)=Z+y(a)V+y(a)^2I,\qquad y(a)=N(1-2a)/(2a).
$$

Take any right inverses $B(9/20)A=I$, $B(5/11)B'=I$. For each $0\le t\le1.0055$ the Lean theorem `violation` gives two labels $i,j$ with

$$
 A_{ij}>t B'_{ij}.
$$

In particular, the [coefficient test](../greenrows/README.md) cannot pass on any such ring. This includes single configurations, rotation classes and more general consistent partitions. It applies even if the reduced matrices are asymmetric and their inverses come from a different construction. Lean proves `¬ GreenRows.Unbounded`.

The result concerns a sufficient condition. The [finite energy comparison](../greendozen/README.md) through twelve sites remains valid. The energy comparison itself at arbitrarily large sizes and the single-transition question in B28 remain open.

## Why the obstruction survives grouping

For a configuration $x$ of odd occupation, summing the $V$ row over all labels gives $2|x|-N$, where $|x|$ counts occupied sites. Hence all the words with the same label have the same occupation count. In particular the product amplitude $u(x)=2^{N-|x|}$ is constant on each class. Write $u=L v$ with $L$ the label indicator and $v$ strictly positive.

Let $M_a$ be the odd-sector Hamiltonian times $2/a^2$ in the alternating gauge. The two row identities give $(N/4)M_a L=L B(a)$. Thus

$$
 w_\alpha=\tfrac{N^2}{4} L A v,\qquad
 w_\beta=\tfrac{N^2}{4} L B' v
$$

solve $M_a w_a=Nu$ for $\alpha=9/20$ and $\beta=5/11$. The [two response estimates](../greenlimit/GreenLimitSeparate.lean) give $\langle w_\alpha,u\rangle>4.3342\|u\|^2$ and $\langle w_\beta,u\rangle<4.3104\|u\|^2$. Entrywise order would give $\langle w_\alpha,u\rangle\le t\langle w_\beta,u\rangle$, a contradiction.

## Verification

From the B28 directory with the pinned Lean toolchain,

```sh
nice -n 10 lake build Kitaev.SpinBase Kitaev.Modulus Kitaev.GroundMomentum Kitaev.PeriodicDoublet
nice -n 10 lake env python3 -B extensions/rowslimit/check.py
```

The [checker](check.py) rebuilds the extension dependencies, audits 16 statements and replays 31 declarations across four modules.
