# An upper bound of $1.95\times10^{-22}$ on the density below 0.47

[Lean statement](PrecisionBound.lean) · [Trial data](precision.json.gz) · [Independent checker](verify.py)

At $\alpha=50000/106383=0.47-1/10638300$ the [variational argument](../trial/README.md#an-upper-bound-from-three-matrices) gives

$$
0\le e(\alpha)\le
\frac{699388767314453125}{3586609063174853437110889919741234774016}
<\frac{195}{10^{24}}.
$$

The estimate holds in the thermodynamic limit.

## Checking the larger trial

The matrix product state has dimension 1,024. Parity splits each of the two matrix inequalities into two blocks of size 512. The [integer verifier](verify.py) checks all $4\cdot512^2=1{,}048{,}576$ entries. Each diagonal entry and each off-diagonal entry has its own permissible range. The largest ratio of deviation to allowance is below $0.092$ in every block.

The [Lean calculation](TrialSlice.lean) evaluates the same matrix polynomials on a vector whose nonzero components are consecutive powers of two. It selects a range of columns at a time. The default widths are 36 columns for the Gram matrices and 12 for the residual matrices. The proof combines the entry bounds over disjoint ranges and then applies the [transfer theorem](../trial/TrialTransfer.lean).

## Verification record

The [integer check](../../verification/lean438/PrecisionBoundExact.log) passed all 1,048,576 entries. The [Lean audit](../../verification/lean438/PrecisionBound.log) checked five theorems, and the [kernel replay](../../verification/lean438/PrecisionBoundReplay.log) verified 406 declarations across all 120 modules. A compiler-generated recursion helper for `fast` lies outside replay. Regeneration at width 12 reproduced every Lean input.

## Reproduce the checks

Build [trial](../trial/README.md#reproduce-the-checks) first and run from B28. The Lean calculation is memory intensive. A single range of twelve residual columns used about 55 GiB in the first check. Reducing `--width` shortens the packed integers and increases the number of modules.

~~~sh
nice -n 19 python3 -B extensions/precision/verify.py
nice -n 19 lake env python3 -B extensions/precision/check.py --jobs 1 --width 12 --resume
nice -n 19 lake env bash -ec '
  export LEAN_PATH=.lake/precision/out:.lake/trial/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/precision/modules.txt
'
~~~
