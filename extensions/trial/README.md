# A density bound just below 0.47

[Lean theorem](TrialBound.lean) · [Axiom audit](../../verification/lean438/TrialBound.log) · [Independent integer check](../../verification/lean438/TrialBoundExact.log) · [Kernel replay](../../verification/lean438/TrialBoundReplay.log)

At $\alpha=50000/106383=0.47-1/10638300$, the limiting energy density satisfies

$$
0\le e(\alpha)<\frac{227}{10^{18}}=2.27\times10^{-16}.
$$

The inequality holds in the thermodynamic limit.

## An upper bound from three matrices

Write $\varepsilon=1/\alpha-2$. Take real square matrices $A,B,U$ of the same size and put

$$
\begin{aligned}
\Phi(X)&=A^\top X A+B^\top X B,\\
\chi(X)&=A^\top X B+B^\top X A,\qquad J=\chi(\chi(I)),\\
C&=\varepsilon^2 I+4(1+\varepsilon)B^\top B-4B^\top J B-2\varepsilon J.
\end{aligned}
$$

[The variational theorem](TrialTransfer.lean) says that if

$$
I-\Phi(I)\succeq0,\qquad U\preceq0,\qquad
C+\Phi(U)-U\preceq\delta I,
$$

as quadratic forms, then $e(\alpha)\le\alpha^2\delta/2$.

To see why, start with a family of vectors $f_j(x)$ on $n$ bits whose total squared norm is $\|x\|^2$. To prepend a bit, use the two families

$$
(f_j(Ax),f_j(Bx)),\qquad (f_j(Rx),0),\qquad R^\top R=I-\Phi(I).
$$

The second family restores the norm exactly after rounding $A$ and $B$. Its contribution to the off-diagonal flip is zero. After two steps the one-bit and two-bit flips have quadratic forms $\chi(I)$ and $J$. The extra cost of a step is then $x^\top C x$. Induction bounds the total expectation of $D_n(\varepsilon)^2$ by

$$
(c+n\delta)\|x\|^2+x^\top Ux.
$$

Here $c$ absorbs the first two steps. The extra branch contributes $(Rx)^\top U(Rx)\le0$. The remaining terms involving $U$ combine to give the last matrix inequality above. [The limit argument](TrialLine.lean) transfers the estimate to the line Hamiltonian, allowing a factor $(1+t)^2$ in the slope for every $t>0$. The boundary terms disappear after division by length, and $t$ can then decrease to zero.

## Exact inputs and tests

The [witness](trial.json.gz) stores two sectors of dimension 128. $A$ preserves parity and $B$ changes it. For each input sector the file stores integer matrices $a,b,y$ with $A=a/D$, $B=b/D$ on that sector, $U=y/D-65536I$ and $D=2^{106}$. The integer field $z$ gives $\delta=z/D$. The entry range for $y$ proves $U\preceq0$.

[TrialInk](TrialInk.lean) defines the integer polynomials for the Gram and residual matrices. The factors clearing denominators are $D^2$ and $50000^2 D^6$. For each resulting $m$-by-$m$ matrix $M$ the check proves $|M_{ij}-mk\,I_{ij}|\le k$ for all entries. This implies positivity by Cauchy–Schwarz. [TrialPacked](TrialPacked.lean) proves that evaluating the polynomial on a column of powers of two checks whole rows at once. The proof includes bounds on all intermediate coefficients. [TrialSound](TrialSound.lean) combines the two parity sectors and applies the variational theorem.

The search used a uniform matrix product state and a linear solve for the potential $U$. Only the final integers enter the proof. The [independent verifier](verify.py) recomputes all 65,536 entry bounds by ordinary matrix multiplication using Python integers.

## Reproduce the checks

Use the [local Lean 4.38 setup](../../verification/README.md#lean-4380-rc2-verification-of-the-base-library) from the B28 directory. The largest process in the Lean build used about 31 GiB.

~~~sh
python3 -B extensions/trial/verify.py
lake env python3 -B extensions/trial/check.py --resume
lake env bash -ec '
  export LEAN_PATH=.lake/trial/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/trial/modules.txt
'
~~~
