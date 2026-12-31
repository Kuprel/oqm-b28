# A two-sided error of one quarter for periodic rings

[Main theorem](TiltError.lean) · [Shift of coupling](TiltMatch.lean) · [Forward estimate](TiltEnergy.lean) · [Average over cuts](TiltAverage.lean) · [Verification log](records/replay.log)

Let $E_N(h)$ be the total ground energy of the physical periodic chain in [B28](https://openquantumproblems.com/p/B28) with the Hamiltonian normalized as half the square of its charge. Write $e(h)$ for its limiting energy per site and $\ell=1-h$. For every $N\ge3$ and $0\le h\le1/2$,

$$
\left|E_N(h)-N e(h)\right|\le
\begin{cases}
h^2+\ell^2/4 & h\le1/3,\\
h\ell & h\ge1/3
\end{cases}
\quad\le\frac14 .
$$

The two formulas agree at $1/3$. This improves the [earlier allowance](../../Kitaev/SpinEstimate.lean) of $\sqrt2\,h$ throughout the window containing the first zero. Both estimates are valid, so one can take the smaller of them.

There is also a bound that depends on the smaller of the two energy densities. Put $v=\sqrt{2\min(e(h),E_N(h)/N)}$. Then

$$
|E_N(h)-N e(h)|\le h^2+\ell v-v^2 .
$$

For example, a single ring with $E_N(h)>15/16$ proves $Ne(h)>11/16$. For a known zero of the density the [joint boundary argument](../interference/README.md) gives a smaller upper bound on $E_N$ when $N\ge4$.

## Looking from the bulk toward one ring

Let $C_N(h)$ be the open energy obtained by deleting just the last cubic term. We retain all linear terms. Set

$$
M=N-2,\qquad r=1+\frac{\ell}{M},\qquad h'=\frac h r.
$$

The first step is the [shifted estimate](TiltMatch.lean)

$$
2C_N(h)\le 2 M r^2 e(h') + h^2-\ell^2/M .
$$

To see why the shift occurs, use the open Pauli representation of the charge. Write $B_i=X_iX_{i+1}$ and $T_i=Z_iB_{i+1}$. Indexing from zero, [adding one site](TiltIncrement.lean) at the left adds the following terms to the square, after padding the old square with an identity.

$$
D(h)=(\ell^2+h^2)I+2h\ell (Z_0+B_0)+2h^2 T_0 .
$$

In the full square, each of $Z$ and $B$ occurs $N-1$ times, while $T$ occurs $N-2$ times. Two operators whose difference is a local operator minus its translate have the same coefficients after [moving the terms to the left](TiltMove.lean). In this sense the open square equals

$$
M r^2 D(h') + (h^2-\ell^2/M)I,
$$

since $rh'=h$ and $Mr(1-h')=(M+1)\ell$. For a direct operator proof apply the lower bound $2C_N I$ to each translated copy in a longer open chain. The differences telescope to two end terms with bounded norms. The [sum of the translated increments](TiltSum.lean) is bounded by the longer open square at $h'$ because the omitted square is positive. Dividing by the number of translates and [passing to the limit](TiltBulk.lean) proves the shifted estimate.

The [charge comparison](../../Kitaev/Modulus.lean) gives $r\sqrt{2e(h')}\le\sqrt{2e(h)}+\ell/M$. Squaring cancels the correction $\ell^2/M$. Together with $E_N\le C_N+h^2/2$ this proves

$$
E_N-Ne \le h^2+\ell\sqrt{2e}-2e .
$$

## Looking from the ring toward the bulk

Write $Q$ for the periodic charge, $F$ for the sum of the linear Majoranas and $U_i$ for the Hermitian cubic involution at site $i$. Then $Q=\ell F+h\sum_i U_i$ and $F^2=NI$. By [fermionic translation](TiltLinks.lean), every $(Q-hU_i)^2$ is bounded below by $2C_N I$. The [exact sum](TiltAverage.lean) is

$$
\sum_i (Q-hU_i)^2=(N-2)Q^2+\ell\{Q,F\}+Nh^2 I .
$$

Multiply by $t\ge0$ and add the [positive square](TiltSquare.lean) $\ell(Q-tF)^2$. The mixed term cancels. Evaluating on a ring ground vector and using $Ne\le C_N+h^2/2$ gives, with $u=E_N/N$,

$$
2t(Ne-E_N-h^2+2u)\le\ell(t^2+2u).
$$

Optimizing gives $Ne-E_N\le h^2+\ell\sqrt{2u}-2u$, including $u=0$. The larger energy minus the smaller therefore satisfies the stated bound at $v$.

Finally $0\le v\le 1-2h$ by the [comparison with the solvable endpoint](../../Kitaev/Modulus.lean). Maximizing the quadratic in $v$ on this interval gives the [piecewise allowance](TiltQuarter.lean). This proof uses no assumption on the number of transitions.

## Verification

The main theorem is `quarter` in the Lean namespace `Theory.KitaevBlock.Tilt`. The size index is $n=N-3$. The two inequalities involving $v$ appear separately as `ring_bound` and `ring_bottom_error`. The independent replay covers 172 declarations in 17 modules, including six dependencies. The audit checks 51 new theorems.

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/tilt/check.py
~~~
