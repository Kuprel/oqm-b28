# Zero density from $8000/16801$ through $1/2$

[Theorem](BalanceBracket.lean) · [Axiom audit](../../verification/lean438/BalanceBracket.log) · [Integer tests](../../verification/lean438/BalanceBracketExact.log) · [Kernel replay](../../verification/lean438/BalanceBracketReplay.log)

For every number $n$ of free bits, Lean proves
$$
 D_n(\varepsilon)^2\succeq I/12000
 \qquad(1/10\le\varepsilon\le801/8000).
$$
Together with the [previous interval](../hundred/README.md), this excludes first determinant roots all the way through $801/8000$. Taking the limiting first root gives
$$
p\le\frac1{2+801/8000}=\frac{8000}{16801}=0.47616213\ldots
$$
and zero energy density throughout $[8000/16801,1/2]$. The argument applies at 503 sites and every larger size. The [separate point proof](../certified/README.md) gives a smaller upper bound on $p$.

## Retaining the two counts

Two neighboring blocks each have 800 possible starting positions for a run of twelve empty bits. The argument keeps the actual number of runs in each block. The [coefficients](BalanceProfile.lean) use the rational interpolation $\varepsilon=(1-t)\,101/1000+t/10$ with $7/8\le t\le1$.

The [matrix tests](BalanceNodes.lean) supply the endpoint inequalities. The [rows](BalanceRows.lean) and [pairs](BalancePairs.lean) handle the two counts, including the diagonal. The arithmetic checks cover 2,404 matrix inequalities, 640,800 cut inequalities and 26,240,000 packed entries. After twenty doublings and an allowance for all further doublings, the [long-chain estimate](BalanceFinal.lean) is
$$
 \frac{427}{4915200}>\frac1{12000}.
$$
The [last step](BalanceBracket.lean) combines this with the short-chain bounds and the root criterion.

## Reproduce the checks

Complete the [previous checks](../hundred/README.md#reproduce-the-checks) first. Run the following commands from the B28 directory.

~~~sh
nice -n 10 python3 -B extensions/balance/verify.py --jobs 1
nice -n 10 python3 -B extensions/balance/rebuild.py
nice -n 10 lake env python3 -B extensions/balance/check.py --jobs 2 --resume
nice -n 10 lake env bash -ec '
  export LEAN_PATH=.lake/balance/out:.lake/hundred/out:.lake/interval98/out:.lake/twin/out:.lake/localized/out:.lake/field/out:.lake/peak/out:.lake/arc/out:.lake/front/out:.lake/band/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/balance/modules.txt
'
~~~

The kernel replay verified all 8,362 declarations in 827 modules. All 23 audited statements use only the standard axioms of propositional extensionality, choice and quotient soundness.
