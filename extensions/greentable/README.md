# Periodic energy comparison through ten sites in Lean

[Main theorem](GreenTableRings.lean) · [Ten sites](GreenTableN10.lean) · [Axiom audit](GreenTableAudit.lean) · [Kernel replay](records/replay.log)

For every periodic ring with $3\le N\le10$ and **every pair of real couplings** $0<\alpha<\beta<1/2$, the theorem `energy10` proves

$$
 \alpha^2 E_N(\beta)\le\beta^2 E_N(\alpha).
$$

Here $E_N$ is the lowest eigenvalue of the physical ring Hamiltonian. The comparison controls the scaled energy $E_N(\alpha)/\alpha^2$. The proof checks the arithmetic for these rings inside Lean. The [combined result](../greendozen/README.md) reaches twelve sites. The [coefficient method fails at large sizes](../rowslimit/README.md).

## What is verified

[GreenRows](../greenrows/README.md) gives the implication from two families of integer identities and inequalities. This directory supplies the input and the proofs of those hypotheses.

1. [Check the rows](GreenTableRows.lean). Use the odd occupation sector. Occupation is bit zero in the Lean basis and a set bit in the integer word, with site zero least significant. The candidate labels group words by cyclic rotation. Check that every label has an odd representative, then enumerate every odd word and verify every entry of both reduced rows against the physical flip formulas.
2. [Check the inverse](GreenTableChecks.lean). With $k$ classes, use $m=2k$, $y=N(1-2\alpha)/(2\alpha)$, $C(y)=\sum_{i=0}^m C_i y^i$ and $P(y)=\sum_{i=0}^m P_i y^i$. Check $(Z+yV+y^2I)C(y)=P(y)I$, $C_i\ge0$ entrywise, $C_m=C_{m-1}=0$, $P_0=P_1=0$ and $P_i>0$ for $i\ge2$. For each entry and each $0\le i<m$ check $C_{i+1} P_i\le C_i P_{i+1}$. At ten sites, $k=52$ and this last step takes $281{,}216$ integer comparisons.
3. [Apply the comparison](GreenTableCertify.lean). The checked data imply that the entries of the inverse are nonincreasing on $y>0$. The [eigenvector comparison](../greenrows/GreenRowsCompare.lean) gives the result on the entire coupling interval.

## How the certificates fit

The [generator](GreenTableMake.lean) proposes natural number literals during elaboration. Starting at $i=m$ with $P_m=1$ and $C_{m-1}=C_m=0$, it works downwards using

$$
 (m-i)P_i=\operatorname{tr}(V C_{i-1}+2Z C_i)\quad (i<m),
 \qquad C_{i-2}=P_i I-V C_{i-1}-Z C_i.
$$

Only nonnegative indices of $C$ are stored. The proof does not depend on the trace recipe or on any claim about the determinant. Each size has a `decide +kernel` proof for the [decoded data](GreenTableBundle.lean).

The labels, representatives and shifted signed matrix entries use 16-bit fields. Each polynomial is a single natural number in base $B=2^s$. The widths $s$ from three to ten sites are $32,32,32,40,64,96,176,312$. The [digit bounds](GreenTableDigits.lean) limit each coefficient to $U=2^{s-15}$. The checker verifies $(\|Z_{a,:}\|_1+\|V_{a,:}\|_1+2)U<B$ for every row $a$. Thus each integer coefficient of the [residual](GreenTableError.lean) has absolute value below $B$. Its value at $B$ is checked to vanish. Successive reduction modulo $B$ proves the polynomial identity coefficient by coefficient.

## Reproduce

From the B28 directory with the pinned Lean toolchain,

```sh
nice -n 10 lake build Kitaev.PeriodicDoublet Kitaev.Cut.Transitions Kitaev.SpinEstimate
nice -n 10 lake env python3 -B extensions/greentable/check.py
```

The [script](check.py) builds prerequisites in a temporary directory, checks all eight sizes, audits 43 statements and replays 207 declarations in 17 modules. No external coefficient files are needed. The ten-site proof used about 23.4 GiB peak resident memory on the test machine.
