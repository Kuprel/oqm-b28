# How high can the density rise after its first zero?

[Lean theorem](EnvelopeBound.lean) · [Axiom audit](../../verification/lean438/EnvelopeBound.log) · [Exact arithmetic](../../verification/lean438/EnvelopeBoundExact.log) · [Kernel replay](../../verification/lean438/EnvelopeBoundReplay.log)

For the first zero $p$ of the energy density on $[0,1/2]$, the new bound is

$$
e(x)<\frac{29929}{20000000000}
=1.49645\times10^{-6}\qquad(p\le x\le1/2).
$$

This limits the height of any return to positive density. Whether a return occurs remains open. The same ceiling holds on the explicit interval $[0.460895973,1/2]$, independently of where $p$ lies.

The [combined result](../results/B28Return.lean) improves the ceiling after a zero to $1.474903125\cdot10^{-6}$ using the tighter lower and upper endpoints. The estimate on the explicit interval above remains valid.

## How the estimates fit together

Set $S(x)=\sqrt{2e(x)}$ and $q=173/100000$. For each of 17 couplings $b$ the [matrix product construction](../trial/README.md) gives a rational bound $S(b)\le s<q$. The auxiliary dimension is 32 or 48. The [two-coupling estimate](../../Kitaev/Modulus.lean) gives

$$
b S(x)\le xs+|b-x|.
$$

Suppose $S(x)\ge q$ and $x\ge L$. If $b(1-q)<L(1-s)$, then $x\le b$ would contradict this estimate. Thus $x>b$, and the same estimate improves the lower bound to $x\ge b(1+q)/(1+s)$. The [interpolation lemma](Envelope.lean) proves this step.

For $x\ge p$ the zero at $p$ gives $pS(x)\le x-p$. Since $p>0.4601$, the assumption $S(x)\ge q$ gives the starting value $L=0.4601(1+q)=0.460895973$. The argument also applies directly to every $x\ge L$.

After all 17 steps the lower bound is $120107427/250002475$. One more step at $b=500/1039$ with $s=0$ puts $x$ inside the [known zero interval](../band/README.md). This contradicts $S(x)\ge q$. Squaring the strict bound gives the stated ceiling.

## Reproduce the checks

Run the [trial](../trial/README.md#reproduce-the-checks) and [band](../band/README.md#reproduce-the-checks) checks first. The independent checker recomputes the matrices and overlaps using integers and rational numbers.

~~~sh
python3 -B extensions/envelope/verify.py
lake env python3 -B extensions/envelope/check.py --jobs 2 --resume
lake env bash -ec '
  export LEAN_PATH=.lake/envelope/out:.lake/trial/out:.lake/band/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/envelope/modules.txt
'
~~~
