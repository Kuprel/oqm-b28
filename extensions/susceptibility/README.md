# A boundary derivative detects zero energy density

The [first bond](../boundary/README.md) is the expectation $B_m(t,r)$ of the flip of the first pair in the nonnegative unit ground vector. Here $t=1/\alpha-2>0$ is the coupling in the tail of $m$ free bits and $r$ is the coefficient of the new bit added on the left.

## Statements

Let $m=n+1$. With the length held fixed, define

$$
\chi_n(t)=\lim_{r\downarrow0} \frac{B_{n+1}(t,r)}{r}.
$$

At $r=0$ the first bond vanishes. [The derivative exists](SusceptibilityExpansion.lean) and $0\le\chi_n(t)\le1$. Write $F_m(t)$ for the minimum of the one-pin squared charge on $m$ free bits. Write $W_m(t,r)$ for the same minimum after the new bit is added. The quadratic coefficient of the energy change is

$$
\lim_{r\downarrow0}\frac{W_{n+1}(t,r)-F_{n+1}(t)}{r^2}=1-\chi_n(t).
$$

The [large-length criterion](SusceptibilityLimit.lean) gives

$$
e(1/(2+t))=0\quad\Longleftrightarrow\quad
\lim_{n\to\infty}\chi_n(t)=1.
$$

At positive energy density there is a constant $c(t)>0$ such that $\chi_n(t)<1-c(t)$ for every sufficiently large $n$.

The convergence statement extends to [any varying sequence](SusceptibilityUniform.lean) with $0<r_m\le t$. Even when $r_m$ tends to zero arbitrarily rapidly, each of the following limits is equivalent to zero energy density.

$$
\frac{B_m(t,r_m)}{r_m}\longrightarrow 1,\qquad
\frac{W_m(t,r_m)-F_m(t)}{r_m^2}\longrightarrow 0.
$$

## The remaining comparison

[Theorem single_of_antitone](SusceptibilityComparison.lean) reduces the single-transition problem to a comparison of finite linear solves. It would suffice to prove that, for every $0<a<b$, there are arbitrarily large $n$ with $\chi_n(b)\le\chi_n(a)$.

This inequality is **open**. The [reversal theorem](SusceptibilityComparison.lean) states what a failure of the single-transition conjecture would imply. For any $d>0$ there would be couplings $a<b$ in the limiting cut-root interval with $b-a<d$, and $x>0$, such that

$$
\chi_n(a)+x<\chi_n(b)
$$

for **all** sufficiently large $n$. In particular, ruling out a persistent increase of fixed size suffices.

## Computing the derivative

Use the ordinary [one-pin charge](../splice/README.md) $C=C_{n+1}(t)$ and its nonnegative unit ground vector $u$ with $Cu=su$, $s>0$. Let $T$ flip the first bit and $J$ flip the first pair, using the one-bit convention $J=T$ when $n=0$. Set $g=1+t$.

The [reversed charge and shifted square](SusceptibilityMatrix.lean) are

$$
B=C+2T,\qquad
M=B^2-s^2I=C^2-s^2I+4(gI-J)\succeq 4t I .
$$

The identity follows from $CT+TC=2(tI-J)$. Compute the [response](SusceptibilitySignal.lean) $z$ by solving

$$
Mz=2Tu,\qquad \chi_n(t)=2\langle Tu,z\rangle.
$$

The off-diagonal entries of $M$ are nonpositive, so the [maximum principle](SusceptibilitySolve.lean) gives $z\ge0$ entrywise. Since $(B-sI)u=2Tu$, the same solution satisfies $(B+sI)z=u$.

To recover the derivative from this solve, write the ground vector of the enlarged chain in two blocks $(x,y)$. At $r=0$ it is $(u,0)$ by [simplicity](SusceptibilitySimple.lean). [Continuity](SusceptibilityContinuity.lean) follows by compactness. For $r>0$ the lower block of the square equation gives

$$
M(y/r)=2Tx+\frac{W_{n+1}(t,r)-s^2-r^2}{r}y.
$$

The scalar multiplying $y$ lies in $[-r,0]$. Thus [the lower block divided by the coupling](SusceptibilityDerivative.lean) tends to $z$. This proves the bond formula since $B_{n+1}(t,r)=2\langle Tx,y\rangle$. Projecting the upper block onto $u$ gives the energy coefficient.

## Uniformity in the chain length

Write $Z_n=1-\chi_n(t)$ and $D_n=t-B_n(t,t)$. The identities

$$
w=M^{-1}u,\qquad
Z_n=2s\langle u,z\rangle=4s\langle Tu,w\rangle,
\qquad D_n=s\langle Tu,u\rangle
$$

transfer estimates on $w$ to estimates on the slope. Since $Mu\le4g u$ entrywise, $u\le4g w$. Thus $D_n\le g Z_n$. At positive density the [first-bond gap](../propagate/PropagationGap.lean) applies.

For the converse let $A=2t+4$ and $P=M+A J$. This choice cancels the off-diagonal contribution of the first pair in the square. The [barrier estimates](SusceptibilityBarrier.lean) give $Pu=4gu+2tJu$ and $\langle h,Ph\rangle\ge4g\|h\|^2$ for $h\ge0$. Put

$$
K_0=0,\qquad K_{k+1}=\frac1{4g}+\frac{A}{2t}K_k,\qquad y_k=(w-K_k u)_+.
$$

Since $P$ has nonpositive off-diagonal entries and $Pw=u+A Jw$,

$$
4g\|y_{k+1}\|^2
\le\langle y_{k+1},P(w-K_{k+1}u)\rangle
\le A\langle y_{k+1},Jy_k\rangle .
$$

Consequently $\|y_k\|\le (A/(4g))^k/(4t)$, uniformly in the length. The [finite estimate](SusceptibilityClip.lean) is

$$
Z_n\le4K_k D_n+\frac{s}{t}\left(\frac{A}{4g}\right)^k.
$$

At zero density $s^2<1/2$ and $D_n\to0$. Choose $k$ large and then $n$ large. This proves $Z_n\to0$.

Finally the [trial vector](SusceptibilityTrial.lean) $(u,r z)$ gives, for every $r>0$,

$$
\left(1-\frac{B_{n+1}(t,r)}r\right)^2
\le\frac{W_{n+1}(t,r)-F_{n+1}(t)}{r^2}
\le Z_n+\frac{r^2}{4t^2}.
$$

This controls arbitrarily small coefficients. For coefficients bounded away from zero use $W_m(t,r)\le F_{m+1}(t)$ when $r\le t$ and convergence of $F_m(t)$ at zero density.

## Reproduction

From the project root run

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/susceptibility/check.py
~~~

The [checker](check.py) builds and replays 57 modules with 726 declaration types, then checks the axiom lists of 97 new theorems. See the [kernel record](records/replay.log) and the [axiom audit](records/axioms.txt).
