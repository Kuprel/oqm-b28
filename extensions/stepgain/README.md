# The cost of comparing two one-pin chains

[Overlap identities](StepGainStep.lean) · [Scaling laws](StepGainLimit.lean) · [Uniform bound](StepGainBudget.lean) · [Single transition tests](StepGainTest.lean)

One can compare **increments** between successive lengths, allowing a loss as large as the length for the squared signal, or the square root of the length for the signal. Either comparison suffices on a set of lengths whose harmonic sum diverges. This gives a sufficient condition with only finite determinants and finite vectors in the comparisons. The comparison itself is open.

## Two steps that are always positive

Use the variable $t=1/\alpha-2>0$ and write $E(t)=e(1/(2+t))$. Remove one pin from the [cut matrix](../../Kitaev/Cut/Cube.lean), giving $A_n(t)=D_n(t)+L_n$ with $L_n$ the parity matrix. For the positive unit ground vector $u$ of $A_n(t)^2$ write

$$
R_n(t)=1+\frac{\sum_{i=1}^n u(e_i)}{u(0)},\qquad
d_n=R_{n+1}-R_n,\qquad G_n=R_{n+1}^2-R_n^2.
$$

Here $e_i$ has one occupied bit. The [one-pin identity](../splice/SpliceSignal.lean) says $A_n(t)u=tR_n(t)u$. Split the next ground vector $v$ into halves $v_0,v_1$ by the first bit, and let $T_n$ flip the first bit of the remaining chain (identity for $n=0$). Projecting the two block equations onto $u$ gives

$$
d_n=\frac{\langle u,v_1\rangle}{\langle u,v_0\rangle},
\qquad
G_n=1-\frac{2\langle u,T_n v_1\rangle}{t\langle u,v_0\rangle}.
$$

In particular $d_n>0$ and $0<G_n\le1$. The two phases force sharply different behavior.

* At $E(t)=0$, both series $\sum_n G_n$ and $\sum_n d_n$ converge by telescoping and the bounded one-pin energy.
* At $E(t)>0$, the two quantities $G_n$ and $\sqrt{n+1}\,d_n$ stay bounded above and away from zero. The lower bound for $G_n$ uses the [first bond estimate](../propagate/PropagationGap.lean). The remaining bounds follow from the factorization of $G_n$ and the square-root growth of $R_n$.

## A uniform bound at moving roots

Fix any positive root $a$ of a finite two-pin determinant. Then $E(a)>0$, so there is a $c>0$ such that $G_i(a)\ge c$ and $\sqrt{i+1}\,d_i(a)\ge c$ at every length. Define

$$
F_i(a,b)=\frac{G_i(b)}{G_i(a)}+\frac{d_i(b)}{\sqrt{i+1}\,d_i(a)}.
$$

For $b>0$ the series $\sum_i F_i(a,b)$ converges exactly when $E(b)=0$. Moreover if $b\ge a$ and $\det D_N(b)=0$, the kernel vector is a trial state for the one-pin square with energy 1. Thus $b^2 R_N(b)^2\le1$ and [budget](StepGainBudget.lean) gives

$$
\sum_{i<N} F_i(a,b)\le \frac{2}{a^2c}.
$$

The constant is independent of both $N$ and $b$. Count index $i$ if either of the inequalities

$$
G_i(a)\le K(i+1)G_i(b),\qquad d_i(a)\le K\sqrt{i+1}\,d_i(b)
$$

holds. Its weight $1/(i+1)$ is then at most $K F_i(a,b)$ for $K\ge0$. The [sum of these weights](StepGainWindow.lean) up to $N$ (exclusive) is at most $2K/(a^2c)$.

## Connection to the original problem

Fix **any** $\varepsilon>0$. A second transition would yield [a fixed root](StepGainReturn.lean) $a$ and, for every sufficiently large $N$, an $N$-cut root $b_N\in(a,a+\varepsilon)$. These are precisely the pairs to which the uniform bound applies. In particular [single_of_order](StepGainTest.lean) proves the following sufficient condition.

For each finite positive root $a$, find $K\ge0$ and a set $S$ with divergent harmonic sum. At arbitrarily large $N$, require that for every positive root $b$ of the $N$-cut determinant in $(a,a+\varepsilon)$, every $i\in S$ below $N$ satisfies at least one of the two inequalities. The set and the constant may depend on the fixed root. The choice between inequalities may vary with $i$ and $b$.

For a fixed real $b$ in that interval, [single_iff_hits](StepGainTest.lean) gives an equivalent form of the single transition claim when quantified over all such $a,b$. Some $K$ must give a divergent harmonic sum of counted indices. Here $K$ may depend on the pair.

## Verification

The [audit](StepGainAudit.lean) checks all 44 new theorems. The [replay](records/replay.log) checks 693 declarations across 60 modules. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/stepgain/check.py
~~~
