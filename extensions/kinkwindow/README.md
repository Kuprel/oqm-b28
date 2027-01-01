# Bounding the adjacent contribution at every length

[Lean reduction](KinkWindowBudget.lean) · [Application to transitions](KinkWindowTest.lean) · [Integer checker](verify.py) · [Integer record](integer.log) · [Lean audit](KinkWindowAudit.lean) · [Replay](records/replay.log)

Write $t=1/\alpha-2$. The [signed energy identity](../kink/README.md) at a cut root reads $t\,u^\top G u=K-3A+B$. Here $K$ is the weight on the kink subspace, $A$ is the adjacent weight and $B$ is a signed sum over longer separations.

For every cut with $n\ge3$ free bits and every positive unit kernel vector $u$, the following bound holds by a computer-assisted proof.

$$
0.098\le t\le 0.18\quad\Longrightarrow\quad 3A<K.
$$

Lean proves the reduction to three local inequalities and the consequence for the transition problem. The integer checker verifies the local inequalities externally. The sign of $B$ remains open. In the stated interval a nonpositive derivative at a root would require $B<0$.

## Two ways to shorten the window

Order the bits with the first bit least significant. Let $x_0,x_1$ denote the two branches at the first bit. Let $\pi x$ average over the last bit. Use the normalized [reflection](../reflectcut/README.md) $W_n$. For two vectors $x,y$ on $n$ bits set $z=-(D_n(t)x+y)$. The [window conditions](KinkWindowCone.lean) are

$$
x>0,\qquad y\ge0,\qquad W_n x\ge0,\qquad W_n z\ge0
$$

entrywise. At a root $(x,y)=(u,0)$ satisfies them, with $z=0$. Both of these operations preserve the conditions.

* Keeping the first bit zero gives $(x_0,y_0+t x_1)$. The new residual is $z_0$.
* Averaging over the last bit gives $(\pi x,\pi y)$. If $y=0$ it remains zero.

For the second operation use $(W_n x)_0=\sqrt2\,W_{n-1}\pi x$. The reflected residual after averaging is $((W_n z)_0+t(W_n x)_1)/\sqrt2$, which is nonnegative. The [projection proof](KinkWindowProject.lean) only uses the two branches of the reflection.

## Local inequalities

Set $J_n(x)=K(x)-3A(x)$. For a vector $w$ on $d\ge0$ bits, let $b(w)$ be its normalized sum and $a(w)$ its normalized alternating sum on the first bit, with $a(w)=0$ when $d=0$. Thus the two sums have factor $2^{-d/2}$, with sign $(-1)^{x_0}$ in the alternating sum. Write $h(w)=b(w)^2-3a(w)^2$. Then

$$
J_0(x)=x(0)^2,\qquad J_{n+1}(x)=J_n(x_0)+h(x_1).
$$

We use $h(w)=2h(\pi w)$ whenever $d\ge2$. It suffices to find a quadratic form $Q$ on two three-bit vectors satisfying these inequalities on the indicated windows.

| Window | Additional condition | Inequality |
| --- | --- | --- |
| Three bits, left end | $y=0$ | $Q(x,0)\le0$ |
| Four bits | none | $Q(x_0,y_0+t x_1)\le h(x_1)+2 Q(\pi x,\pi y)$ |
| Three bits, right end | $z=0$ | $0<J_3(x)+Q(x,y)$ |

Extend $Q$ to longer windows by doubling its value after averaging the last bit. The middle inequality then holds at every length of at least four bits. Keeping the first bit zero repeatedly preserves $z=0$. Summing the middle inequalities from the full vector down to three bits cancels all intermediate forms. The right inequality gives $J_n(u)+Q_n(u,0)>0$ and the left inequality gives $Q_n(u,0)\le0$.

## Exact matrix verification

The files with prefixes q, n and s in the data directory are integer matrices. Each row occupies one line. The checker uses the two intervals with successive endpoints $98,130,180$ in units of $1/1000$. For an endpoint $p$, let $q_p$ be the symmetric 16 by 16 matrix and $N_{p,j}$ the entrywise nonnegative symmetric matrix for branch $j$ (interior, left, right in that order). Put $L=10^7$ and $S=4000$. Interpolate $q$ and $N_j$ linearly in each interval, and use $Q(x,y)=(x,y)^\top q(x,y)/L$.

Use a coordinate vector $v=(x,y)$ of length 32 in the interior. At either end use $v=x$ of length 8 and substitute $y=0$ or $y=-D_3(t)x$ as appropriate. The checker constructs linear maps $P,R,X$ as follows.

* In the interior, $Pv=2S(\pi x,\pi y)$ and $Rv=S(x_0,y_0+t x_1)$.
* At the left end $Pv=0$ and $Rv=S(x,y)$. At the right end $Pv=S(x,y)$ and $Rv=0$.
* In all branches $Xv=S(x,y,c W x,c W z)$ with $c=1$ in the interior and $c=\sqrt2$ at an end. This keeps every entry integral at the two endpoints.

Write $T$ for the symmetric matrix representing $8h(x_1)$ in the interior, zero at the left end and $8J_3(x)$ at the right end. Put $k=4$ in the interior and $k=8$ at the ends. The checker proves positive definiteness of

$$
L S^2 T+k P^\top q P-8 R^\top q R-8 X^\top N_j X.
$$

Because $Xv$ is entrywise nonnegative, the subtracted last quadratic form is nonnegative before subtraction. Removing this subtraction and dividing by $8 L S^2$ gives the desired inequalities, strictly for a nonzero input.

Each map is affine in the interpolation parameter $\lambda$. Expand the three factors of each product and the constant term, the latter multiplied by $((1-\lambda)+\lambda)^3$. For $0\le r\le3$ the checker groups all terms with $r$ upper endpoints into the coefficient of $(1-\lambda)^{3-r}\lambda^r$. These weights are nonnegative and at least one is positive. All 24 coefficient matrices pass two independent tests. Fraction-free elimination checks the leading minors. Subtracting the supplied integer square $E^\top E$ for each coefficient leaves a symmetric matrix with positive diagonal strictly dominating each absolute off-diagonal row sum. The record gives the minimum surplus for each of the four coefficients.

## Reproduction

With the base library built, run from the repository root

~~~sh
nice -n 10 python3 -B extensions/kinkwindow/verify.py
nice -n 10 lake env python3 -B extensions/kinkwindow/check.py
~~~

The integer check uses Python 3.10 or newer and its standard library. The Lean checker audits 24 statements and replays 78 declarations across four modules.
