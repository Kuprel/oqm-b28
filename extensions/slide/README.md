# Inserting one bit anywhere in a cut chain

[Reflection](SlideOpposite.lean) · [Charge identity](SlideWard.lean) · [Mixed bound](SlideMixed.lean) · [Center](SlideUniform.lean) · [Tests](SlideTest.lean) · [Replay](records/replay.log)

At arbitrary neighboring sizes, one overlap ratio is known exactly at the center of an even cut. For a pair of positive determinant roots this determines another ratio up to an error controlled by the root spacing. The argument works at every position with the same error estimate.

Lean proves the estimates and necessary conditions for another transition. Whether they exclude another transition for unbounded sizes remains open.

## Two ways to insert a bit

Use the [cut charge](../turn/README.md) $D_n(t)$ on $n$ free bits at parameter $t=1/\alpha-2$. Let $u,v$ be positive unit ground vectors of the squares of $D_n(t),D_{n+1}(r)$, respectively, with $t,r>0$. The argument first allows arbitrary signed ground values.

For $0\le i\le n$, let $E_i^b$ insert a new bit of value $b$ before position $i$, numbering from zero. At $i=n$ this appends the bit. Let $X_i$ flip bit $i$ of the shorter chain, with $X_n=I$. Write

$$
S_i=E_i^0+E_i^1 X_i,\qquad
A_i=\langle v,E_i^0 u\rangle,\quad H_i=\langle v,E_i^1 X_i u\rangle,\quad h_i=H_i/A_i.
$$

The [Walsh transform](../walsh/README.md) sends a zero insertion to a sum of two insertions at $j=n-i$.

$$
K_{n+1} E_i^0 = S_j K_n.
$$

The [induction](SlideReflect.lean) uses that $S_j$ commutes with both operations in the recursion for $K_n$ on the available positions. Each ground vector is fixed by its normalized transform. Taking inner products gives

$$
\sqrt2 A_i=A_j+H_j,\qquad \sqrt2 H_i=A_j-H_j.
$$

In particular [Lean proves](SlideRatio.lean) $0<h_i<1$ and $(1+h_i)(1+h_j)=2$. For $n=2i$ this gives $h_i=\sqrt2-1$ exactly.

## The bit just before the insertion

Suppose now that $D_n(t)u=D_{n+1}(r)v=0$. Let $Q_i$ multiply an entry by its bit at $i-1$, taking $Q_0=0$. Define

$$
M_i=\langle v,S_i Q_i u\rangle,\qquad m_i=M_i/A_i.
$$

Write $P_i$ for the sign from the parity of the first $i$ bits and put $Y_i=E_i^1 P_i$. The [rectangular matrix identity](SlideWard.lean) is

$$
D_{n+1}(r)Y_i + Y_i D_n(r) = r E_i^0-2 E_i^1 X_i+2 S_i Q_i.
$$

To prove it, split both chains at the first bit. Moving the insertion one step to the right supplies opposite signs in the two blocks of $Y$. The extra terms cancel except when the preceding bit is the first one, which gives the term involving $Q_i$.

Pairing with the two kernels gives the exact identity

$$
r A_i-2 H_i+2 M_i=(r-t)\langle v,Y_i\Gamma_n u\rangle,
$$

where $\Gamma_n$ is the direction of the charge. Each of its $n+1$ signed flips contributes [at most $A_i$ in magnitude](SlideAbsolute.lean). Indeed, discarding signs leaves a translate of $E_i^0 u$. Both $v$ and $E_i^0u$ have nonnegative transforms by the reflection formula. A translate changes only the signs of the transform entries. Thus

$$
\left| h_i-m_i-\frac r2\right| \le \frac{(n+1)|r-t|}{2}.
$$

This controls the full profile even when the overlaps themselves are small. For example, with $z=(r-(n+1)|r-t|)/2\ge0$, [every site](SlideUniform.lean) obeys

$$
z+m_i\le h_i\le\frac{1-z}{1+z}.
$$

## What a return to positive density would require

Let $p$ be the first zero of the periodic ground energy density. If the density were positive again in $[p,1/2]$, fix any $\varepsilon>0$. The [root sequence](../turn/README.md) and the [simultaneous estimate](SlideRange.lean) supply pairs $0<t<r\le1$ of interior roots at neighboring sizes outside an exceptional set of $n$ with finite sum of $1/(n+1)$. Both direction expectations are nonpositive. The **same pair** must satisfy

$$
\left|h_i-m_i-\frac r2\right|<\varepsilon r\qquad(0\le i\le n).
$$

For arbitrarily large even $n=2i$, there must be such a pair with

$$
\left|m_i-\left(\sqrt2-1-\frac r2\right)\right|<\varepsilon r.
$$

Consequently it suffices to [exclude this last inequality](SlideTest.lean) for one fixed $\varepsilon>0$ at all sufficiently large even cuts under these hypotheses. A second test in the same file uses a lower bound on the difference between two values of $h_i-m_i$.

## Verification

The [audit](SlideAudit.lean) covers 83 theorems. The [kernel replay](records/replay.log) checks 684 declarations in 61 modules. With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/slide/check.py
~~~
