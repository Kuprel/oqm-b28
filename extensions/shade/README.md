# A bound for replacing a marked step

Let $P_j,R_j$ count [paths on the cut cube](../hinge/README.md), of length $L=2k$ with $j$ marks, with $R$ requiring one extra flip of the first two bits at the midpoint. For **all** $n,k,j$ the following two inequalities hold.

$$
 R_j\le P_j,\qquad 2(j+1)P_{j+1}\le 3(L-j)P_j .
$$

The first is [le_straight](ShadePairing.lean) and the second is [successive](ShadeRatio.lean), written without natural number subtraction. In particular $R_{j+1}\le P_j$ whenever $5j+2\ge 3L$.

If the density becomes positive again after its first zero, then for every sufficiently large cut and, at that cut, for every sufficiently large even half-length, there must be an index $i$ such that

$$
 5i+7<3L,\qquad R_{i+1}\le P_i,\qquad R_{i+2}>P_{i+1},\qquad
 R_{i+2}P_i>R_{i+1}P_{i+1}.
$$

Thus [it would suffice](ShadeSearch.lean) to rule out the last strict inequality among the first three fifths of adjacent pairs for arbitrarily large cuts and arbitrarily large even half-lengths per cut. This leaves an open condition on that range. The proof works with integer products throughout the comparison and needs no division by a path count.

## The two positivity conditions

Write $A$ for the unmarked moves excluding the single unconditional stay, $U=I+A$, $B$ for the marked moves, $T$ for the first flip, and $J$ for the first two flips. These matrices are symmetric. A vector is in the cone if it is nonnegative both entrywise and after the ordinary unnormalized Walsh transform. The proof [defines the second condition recursively](ShadeCone.lean). On a vector with halves $a,b$, require it on $a+b$ and $a-b$. At zero bits require a nonnegative scalar. Two vectors satisfying the second condition have nonnegative inner product, by polarization on the two halves.

The [operators](ShadeFlips.lean) $I\pm T$ and $I\pm J$ preserve the second condition. As a result, $x^\top Jy\le x^\top y$ for any two vectors in the cone. Also, both $a+Jb$ and $a-Jb$ satisfy the second condition when $(a,b)$ does. For example,

$$
 2(a+Jb)=(I+J)(a+b)+(I-J)(a-b).
$$

The [recursion on one more bit](ShadeBlocks.lean) is

$$
 A'=\begin{pmatrix}A+4I&0\\0&A+4J\end{pmatrix},\qquad
 B'=\begin{pmatrix}B+4I&2T\\2T&B\end{pmatrix}.
$$

The sum and difference of the output halves under $A'$ are $A(a\pm b)+4(a\pm Jb)$. Under $B'$ they are $B(a\pm b)+2[(I\pm T)(a\pm b)+(a\mp b)]$. Thus both move types [preserve the cone](ShadeStable.lean). Starting with all ones, [each coefficient vector](ShadeFields.lean) stays in the cone separately. Apply the bound on $x^\top Jy$ to every term of the convolution of the two half-paths to get $R_j\le P_j$.

## Where the factor 3/2 comes from

Use the [correction matrix](ShadeReserve.lean)

$$
 H_0=0,\qquad H_{n+1}=\operatorname{diag}(H_n+4(I-J_n),H_n).
$$

It preserves the second positivity condition by the same sum and difference recursion. Entrywise,

$$
 3A_n-2B_n-H_n-4(I-J_n)\ge 0.
$$

In fact, on adding a bit the difference becomes two copies of its previous value with $8J_n$ added in the lower diagonal block. Testing against vectors in the cone uses ordinary positivity for the entrywise difference and transform positivity for $H_n$. This yields the [stronger comparison](ShadeReplace.lean)

$$
 2x^\top B_n y+3x^\top y+4x^\top(I-J_n)y\le 3x^\top U_n y .
$$

Finally count each path once per possible distinguished mark. For each fixed position, fix the numbers of marks before and after it. Both sides of that position give vectors in the cone, so replacing $B$ there with $U$ bounds the sum by $3/2$ times the corresponding unmarked count. Each path with $j+1$ marks is counted $j+1$ times on the left and each path with $j$ marks is counted $L-j$ times on the right. [The formal induction](ShadeRatio.lean) retains an arbitrary starting vector in the cone and splits at the first step.

## Verification

The [audit](ShadeAudit.lean) covers all 68 new theorems. The [kernel replay](records/replay.log) checks 482 declarations across 43 modules. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/shade/check.py
~~~
