# Periodic energy comparison through twelve sites

[Combined theorem](GreenPackDozen.lean) · [Twelve-site input](GreenPackSeed12.lean) · [Verification](GreenPackN12.lean) · [Axiom audit](GreenPackAudit.lean) · [Kernel replay](records/replay.log)

For the ground energy of the physical periodic chain, Lean proves

$$
\alpha^2 E_N(\beta)\ \le\ \beta^2 E_N(\alpha)
\qquad (3\le N\le12,\quad 0<\alpha<\beta<1/2).
$$

The theorem `energy12` uses the Lean index $n=N-3$. It combines the [three- through ten-site result](../greentable/README.md), the [eleven-site result](../greenpack/README.md) and the twelve-site proof here. **The parameters range over real numbers.** [Lean now proves](../rowslimit/README.md) that the coefficient certificates cannot hold at arbitrarily large sizes. The energy inequality remains open in that regime.

## Twelve sites

The [input construction](../greenpack/GreenPackGenerate.lean) proposes a class label for each of 2,048 odd configurations. The first check validates the rows throughout each of the 172 proposed classes. For the polynomial recurrence of degree $m=344$, the generator packs each row of 172 coefficients into one natural number in base $2^{2120}$. The data are generated locally on each build.

Lean checks the [inverse equations and coefficient comparisons](../greenrows/README.md) in 87 batches. The first 86 cover four degrees each, the last covers degree 344. There are $344\cdot172^2=10{,}176{,}896$ adjacent coefficient comparisons. The [soundness proof](../greenpack/GreenPackTest.lean) justifies the digit bounds and checks all conditions of the inverse criterion. The input generator supplies data only. Each batch has a separate proof by kernel reduction.

## Reproduce

From the B28 directory with the pinned Lean toolchain,

```sh
nice -n 10 lake build Kitaev.PeriodicDoublet Kitaev.Cut.Transitions Kitaev.SpinEstimate
nice -n 10 lake env python3 -B extensions/greendozen/check.py
```

The [checker](check.py) rebuilds prerequisites in a temporary directory, audits 91 statements and replays 181 declarations in the three new modules. Allow several GiB of free space under `TMPDIR` and at least 20 GiB of available RAM. The twelve-site seed file alone takes about 2.5 GiB.
