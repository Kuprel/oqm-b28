# An unconditional four-bit estimate in Lean

[Main theorem](KinkMatrixResult.lean) · [Window maps](KinkMatrixMaps.lean) · [Target forms](KinkMatrixWeight.lean) · [Certificate data](KinkMatrixTables.lean) · [Axiom audit](KinkMatrixAudit.lean) · [Replay](records/replay.log)

For every $n\ge3$, let $u$ be a positive unit vector in the kernel of $D_n(t)$. The [kink decomposition](../kink/README.md) writes $t\,u^\top G u=K-3A+B$. The theorem `adjacent_bound` proves

$$
49/500\le t\le 9/50 \quad\Longrightarrow\quad 3A<K.
$$

The theorem `long_negative` deduces that a nonpositive total slope at such a root requires $B<0$. This leaves open the sign of the sum over longer separations.

## From integers to all lengths

The [four-bit argument](../kinkwindow/README.md) shortens a cut at either end and telescopes a quadratic form. Here Lean supplies all three local hypotheses for every point in the interval. The proofs use the [matrix library](../kinkmatrix/README.md).

1. [Tables](KinkMatrixTables.lean) gives integer matrices. Rows are stored as nonnegative integer literals, with a fixed number of bits per entry and a signed offset. In a stacked pair of vectors the outer binary branch selects the vector, then the remaining bits index the chosen vector. Accordingly these tables permute the corresponding rows and columns of the standalone [integer data](../kinkwindow/verify.py).
2. [Layout](KinkMatrixLayout4.lean) specifies the exact operators at either end and in the interior. Lean checks the decoded tables against the operators at all three nodes, including the charge and the reflected residual. The [sign proof](KinkMatrixSignals.lean) relates the interpolated maps to the window conditions.
3. [Weight](KinkMatrixWeight.lean) computes the target quadratic forms by summing the last bit and taking a difference at the first bit. The integer identities for the three targets are checked by kernel reduction.
4. Four strict positivity checks and two nonnegativity checks are made for each of the six segments below. The matrices checked for strict positivity are $8\times8$ at either end and $32\times32$ in the interior. No eigenvalue approximation enters these proofs.

| $1000t$ | Left end | Interior | Right end |
| --- | --- | --- | --- |
| $[98,130]$ | [Left98](KinkMatrixLeft98.lean) | [Core98](KinkMatrixCore98.lean) | [Right98](KinkMatrixRight98.lean) |
| $[130,180]$ | [Left130](KinkMatrixLeft130.lean) | [Core130](KinkMatrixCore130.lean) | [Right130](KinkMatrixRight130.lean) |

The [local inequalities](KinkMatrixLocal.lean) combine the signs and the matrix results. The [final proof](KinkMatrixResult.lean) interpolates on each segment, then invokes the length reduction.

## Reproduction

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/kinklocal/check.py
~~~

The checker builds the dependencies and the 13 modules, audits 86 statements and replays 287 declarations. It needs no Python numerical libraries or external certificate files.
