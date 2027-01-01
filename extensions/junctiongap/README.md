# A gap constraint from the two separated chains

[Rotation](JunctionGapRotation.lean) · [Norm identity](JunctionGapCompanion.lean) · [Orthogonality](JunctionGapPlane.lean) · [Arm estimates](JunctionGapExcited.lean) · [Addition](JunctionGapLift.lean) · [Product bound](JunctionGapProduct.lean) · [Transition test](JunctionGapTest.lean) · [Replay](records/replay.log)

Consider a [second zero at a weakened bond](../weakbond/README.md) of the signed cut. Write $A$ for the charge with the bond removed and $J$ for the symmetric orthogonal matrix representing that bond. Let $u,v$ be unit kernel vectors at strengths $1,h$, respectively, with $0<h<1$. Then

$$
 Au=Ju,\qquad Av=hJv .
$$

In the [junction coordinates](../../Kitaev/Cut/Join.lean) the separated charge has the form $A=C\otimes X\otimes I+I\otimes Z\otimes B$, where $C,B$ are the charges of the left and right arms with the pins facing the junction removed. Their positive ground vectors $x,y$ have signed values $a,b$. Put $d=a^2+b^2$.

Suppose that $c\ge0$ is a common lower bound for the gaps of **the two separated arms**. This means that $C^2$ is bounded below by $a^2+c$ on $x^\perp$, and $B^2$ by $b^2+c$ on $y^\perp$. Lean proves

$$
 \boxed{d(d+c)\le h^2<1}.
$$

This condition complements the [bounds for the two coupled chains](../weakarm/README.md). It can exclude all weaker strengths at a candidate bond if $d(d+c)\ge1$. When the arm gaps are small, the inequality can still allow strengths just below one. The theorem `single` reduces the single-transition question to excluding the remaining strengths at candidate interior roots for arbitrarily large lengths. That exclusion remains open.

## The comparison vector

Set $R=I\otimes XZ\otimes I$. Then $R^\top=-R$, $R^2=-I$, $AR=-RA$ and $RJ=JR$. For any real $r,s$ define

$$
 z=v-ru-sRu,\qquad z'=hu-rv-sRv .
$$

The [two norm identities](JunctionGapCompanion.lean) are $\|Az\|=\|z'\|$ and $\|Az'\|=h\|z\|$. Since $A^2\ge dI$, the second identity gives $d\|Az\|^2\le h^2\|z\|^2$. Also $z$ cannot vanish, since $A$ preserves norms on the plane spanned by $u,Ru$, while $\|Av\|=h<1$.

Choose $r,s$ to make $z$ orthogonal to $w=x\otimes(1,1)\otimes y$ and $Rw$. The determinant of the two equations is $(w^\top u)^2+((Rw)^\top u)^2>0$ by positivity of $w,u$.

## Removing both ground directions

Let $P=xx^\top$ and $Q=yy^\top$, with the identity on the junction bit implicit. After subtracting the two arm estimates from $A^2-(d+c)I+cP\otimes Q$, what remains is

$$
 c(I-P)\otimes(I-Q)\ge0 .
$$

The projection $P\otimes Q$ equals $(ww^\top+(Rw)(Rw)^\top)/2$ and kills $z$. Therefore $(d+c)\|z\|^2\le\|Az\|^2$. Combining the two bounds and cancelling $\|z\|^2>0$ gives the result.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/junctiongap/check.py
~~~

The checker rebuilds all dependencies, audits 31 statements and replays 63 declarations across seven new modules.
