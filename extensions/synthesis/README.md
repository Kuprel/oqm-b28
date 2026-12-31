# One theorem for the bounds and the remaining question

[Combined theorem](B28Verified.lean) · [Finite comparison](B28Failure.lean) · [Squares](B28Squares.lean) · [Proof checks](check.py) · [Axioms](records/axioms.txt) · [Kernel replay](records/replay.log)

The Lean theorem `Theory.B28.verified` has no hypotheses. It applies to the periodic ground energies in [B28](https://openquantumproblems.com/p/B28). Write $E_N(x)$ for the minimum eigenvalue of the periodic Hamiltonian on $N$ sites and $e(x)$ for its limiting energy density. The theorem supplies the following conclusions.

* The limit exists and is continuous on $[0,1/2]$. At each coupling $|E_N-Ne|\le1/4$ for every $N\ge3$.
* The least zero $p$ satisfies $0.460135+2/10^{28}<p<u=100000/212943<0.46961$. The density is positive below $p$ and zero on a neighborhood of $u$. A separate interval of zeros covers $[500/1049,1/2]$.
* At $p$ and $u$, the strict bounds $0<E_N<0.152468363$ hold for $N\ge4$. In particular $0<E_N/N<0.000303118018$ for every $N\ge503$.
* From $500/1031$ through $1/2$, the ground space is two-dimensional and the gap has a uniform positive lower bound. For at least $10^9$ sites the gap is at least $6/10^4$.
* The [integer condition](../probe/ProbeInteger.lean) below is equivalent to the existence of a single transition. Proving that the condition holds remains open.

## What one exceptional ring would imply

In row $m$ of the [grid test](../mesh/README.md) let $H_m$ be the number of failed samples before the last passing sample, in order of decreasing coupling. This is `Probe.missing m`. No value of $p$ enters its definition. The unresolved statement is

$$
\forall d\in\mathbb N_{>0},\quad \exists m\ge d,\qquad dH_m<m.
$$

For any $x\in[p,1/2]$, the grid theorem bounds $968m^2 e(x)<(H_m+21)^2$. Combining this with the [two-sided error estimate](../tilt/README.md) gives the new [finite comparison](B28Failure.lean) for all $N\ge3$ and $m\ge1$,

$$
968m^2(E_N(x)-1/4) < N(H_m+21)^2.
$$

Thus a single value $E_N(x)>1/4$ forces $d H_m\ge m$ for every $m\ge d$, where one can use any positive integer $d$ with $2d^2(E_N(x)-1/4)\ge N$. Indeed, $dH_m<m$ would imply $d(H_m+21)<22m$, contradicting the displayed inequality since $968=2\cdot22^2$.

**Square sizes.** Take $N=d^2$ with $d\ge2$. If $E_{d^2}(x)\ge3/4$ for even one $x\in[p,1/2]$, each subsequent row $m\ge d$ must have at least $\lceil m/d\rceil$ omissions. Conversely, a single row $m\ge d$ with $dH_m<m$ bounds $E_{d^2}(x)<3/4$ simultaneously on that whole interval. At positive density all sufficiently large squares exceed this energy threshold. These implications and the resulting equivalence are checked in [B28Squares](B28Squares.lean). When $x\ge u$ the [explicit obstruction](B28Verified.lean) requires no knowledge of $p$.

## Reproduction

Use the pinned Lean release and library. The [point proof guide](../certified/README.md) gives the requirements. Run the following from the repository root after the library and point proof including the bracket, using the same `$work` for the trusted point output. The first loop also gives the order for the [earlier zero interval](../interval98/README.md). Completed outputs from the same revision can be reused.

~~~bash
for d in count depth lift credit band front arc peak field localized twin interval98
do
  nice -n 10 lake env python3 -B "extensions/$d/check.py" --jobs 1 --resume || exit 1
done

extra=$(mktemp -d)
nice -n 10 lake env python3 -B extensions/neighborhood/check.py \
  --base certified --bracket --work "$work" --out "$extra/near"
nice -n 10 lake env python3 -B extensions/interference/check.py \
  --base certified --work "$work" --out "$extra/joint"
nice -n 10 lake env python3 -B extensions/synthesis/check.py \
  --work "$work" --neighborhood "$extra/near" --interference "$extra/joint" \
  --out "$extra/summary"
~~~

The final command builds and [replays 80 dependencies](records/dependencies.log), reusing six surface modules checked by the joint trial. It checks all 17 [axiom lists](B28Audit.lean) and replays 25 declaration types in three new files without skipping any. The numerical point, lower and interval proofs have their own checks. The last equivalence in `verified` does not assert either side.
