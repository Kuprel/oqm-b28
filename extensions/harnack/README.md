# A single-spin test for the energy density

Write $t=1/\alpha-2>0$. Use the [one-pin charge](../splice/README.md) $C_{n+1}(t)$ on $n+1$ free bits. Let $u$ be the nonnegative unit ground vector of $C_{n+1}^2$. It satisfies $Cu=su$ with $s>0$. Write $X_i$ for the flip of bit $i$, numbered from zero at the left. Set $X_i=I$ past the end.

Measure the overlap of $u$ with its single-bit flip,

$$
A_{n,i}(t)=\langle u,X_i u\rangle.
$$

This is the affinity of the probability distribution $u^2$ and the same distribution with bit $i$ flipped. The test uses neither a derivative nor an energy eigenvalue.

## Results

At **every fixed distance** $i$ from the left end, [the exact test](HarnackTest.lean) is

$$
e(\alpha)=0\quad\Longleftrightarrow\quad
\sum_{n=0}^{\infty} A_{n,i}(t)^2<\infty .
$$

At positive density there are $c,C>0$ depending on $t$ and $i$ such that, for all sufficiently large $n$,

$$
c\le(n+2)A_{n,i}(t)^2\le C.
$$

Thus [zero density is also equivalent](HarnackGrowth.lean) to $\liminf_{n\to\infty}(n+2)A_{n,i}^2=0$.

For a moving position $i_n$, the [weighted test](HarnackTest.lean) uses an explicit constant $R=R(t)$ below. If

$$
\sum_n \frac{1}{(n+2)R^{4i_n}}=\infty,
$$

then zero density is equivalent to convergence of $\sum_n A_{n,i_n}^2/R^{2i_n}$. At zero density, [the estimate](HarnackAffinity.lean)

$$
\sum_n \frac{t^2 A_{n,i_n}^2}{R^{2i_n}}\le \tfrac12-t^2
$$

holds for **every** sequence of positions.

## A finite upper bound

Let $D_n=t-B_n(t,t)=s A_{n,0}$ be the [first-bond deficit](../boundary/README.md), and let $F_m$ be the lowest eigenvalue of $C_m^2$. For every $m\le n$ the [finite comparison](HarnackBlock.lean) gives

$$
F_m\le 1+2(t+2)(m+1)R^m D_n,\qquad
2(2+t)^2e(\alpha)\le \frac{3+2t}{m+1}+2(t+2)R^m D_n .
$$

The cost of moving the observation one step is a fixed factor. The [earlier estimate](../propagate/README.md) used a quadratic inequality at each step. The present estimate is for the ordinary chain with all coefficients equal to $t$. The constants can be very large.

## A uniform Harnack inequality

Set $F=X_i X_{i+1}$ for this paragraph. The key [entrywise estimate](HarnackPair.lean) is

$$
R^{-1}u\le Fu\le Ru .
$$

It holds for every bit, every configuration and every chain length. The proof uses the direction of the interactions.

Write $F_j=X_j X_{j+1}$ and $H=s^2I-C^2$, so $Hu=0$. [The off-diagonal entries](HarnackMinor.lean) satisfy $H_{xy}\ge2t(F_j)_{xy}$ for all $j$. Conjugation by $X_i$ changes [only one subsequent flip rate](HarnackSwitch.lean). For the pair $F$ this gives

$$
FHF\le H+4(F_{i+1}+F_{i+2})+\delta I,\qquad \delta=8(1+t),
$$

entrywise. Define

$$
\beta(c)=2c+c^2/t,\quad B=\beta(\beta(\beta(4))),\quad
\rho=2(B+\delta),\quad \mu=\rho/4+\delta,\quad
K=2+\mu/(2t),\quad R=K^2 .
$$

We [construct vectors](HarnackStep.lean) $v_i$ from right to left satisfying

$$
u\le v_i\le K^4u,\qquad (H+B F_i)v_i\le\rho v_i .
$$

Beyond the chain take $v_i=u$. For the induction step put

$$
w=u^{3/4}(v_{i+1}v_{i+2})^{1/8}
$$

entrywise. Then $u\le w\le Ku$. A [geometric-mean inequality](HarnackMean.lean) combines two positive supersolutions for matrices $H+\beta(c)E$ and $H+\beta(c)G$ into one for $H+c(E+G)$, averaging their two scalar bounds. It needs $E,G\ge0$ and $H_{xy}\ge t(E+G)_{xy}$ off the diagonal. For $x\ne y$ the scalar comparison is

$$
(H+c(E+G))_{xy}^2
 \le (H+\beta(c)E)_{xy}(H+\beta(c)G)_{xy}.
$$

Combine the two later vectors and [take the mean with $u$ twice](HarnackMix.lean). Adding the diagonal shift gives $Hw\le\mu w$ and $H(Fw)\le\mu Fw$.

For the [maximum principle](HarnackContact.lean), let $q$ be the largest entry of $u/(Fw)$. At a maximizing coordinate $x$, the vectors $u$ and $qFw$ agree. Comparing them under $H-2tF$, which has nonnegative off-diagonal entries, gives

$$
-2t(Fu)_x\le q\mu(Fw)_x-2tq w_x.
$$

Since $Fu\le Fw$ and $w_x\ge u_x=q(Fw)_x$, we get $2tq^2\le q\mu+2t$. In particular $q\le 1+\mu/(2t)$. Hence $Fu\le qw\le R u$. Now take $v_i=w+Fw$. The [choice of constants](HarnackRadius.lean) ensures $v_i\le (K+KR)u\le K^4u$ and $\mu+B\le\rho$. This completes the induction.

The inequalities for $F_i$ [move a single flip](HarnackSignal.lean) from position zero to position $i$ at cost $R^i$ in either direction. Therefore

$$
R^{-i}D_n\le s A_{n,i}\le R^i D_n .
$$

At zero density we have $s\ge t$ and $\sum D_n^2\le 1/2-t^2$. At positive density $D_n$ is eventually bounded away from zero, $D_n\le t$ and $s^2/(n+2)$ tends to $2(2+t)^2 e(\alpha)>0$. These facts give the fixed-site dichotomy. The finite comparison follows by using the same inequalities on all of the first $m+1$ flips in the [block argument](../propagate/PropagationBlock.lean).

## The remaining comparison

The [single-transition theorem](HarnackTransition.lean) would follow from eventual order of $A_{n,0}(a)\le A_{n,0}(b)$ for each close pair $a<b$ in the [limiting cut-root interval](../descent/README.md). Precisely, fix any $d>0$ and take $\mathrm{rootLimit}<a<b\le\mathrm{lastLimit}$ with $b-a<d$. The order is **open**.

A weaker sufficient condition allows arbitrary fixed sites $i,j$, a finite factor $L$ and any injective choice of lengths $f$. It suffices to have $A_{n,i}(a)^2\le L A_{f(n),j}(b)^2$ eventually. An equivalent test uses partial sums $S_{t,i}(m)=\sum_{n<m} A_{n,i}(t)^2$. For each pair it asks for fixed $i,j$, $c$ and $L\ge0$ such that

$$
S_{a,i}(m)\le c+L S_{b,j}(m)
$$

for arbitrarily large $m$.

## Reproduction

From the project root run

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/harnack/check.py
~~~

The [checker](check.py) builds and replays 57 modules with 752 declaration types, then checks the axiom lists of 116 new theorems. See the [kernel record](records/replay.log) and the [axiom audit](records/axioms.txt).
