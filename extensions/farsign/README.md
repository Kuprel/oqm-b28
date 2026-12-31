# Where a negative contribution must occur

[Main theorem](FarSignRemote.lean) · [Fixed-distance test](FarSignTest.lean) · [Root separation](FarSignGap.lean) · [Replay record](records/replay.log)

Suppose the periodic energy density becomes positive again above its first zero. Then the [increasing sequence of interior roots](../turn/README.md) forces specific negative signed overlaps. This extension proves that the sites producing them must include sites at least logarithmically far from the left boundary. The proof also gives a lower bound on the separation of consecutive roots. Both conclusions hold without finite-size checks. Ruling out the negative contributions remains open.

## The individual signed flips

Write $N=n+1$ and choose positive roots $t<r\le1$ at sizes $n,n+1$ respectively. Let $u$ be a positive unit vector in the kernel of $D_n(t)$, and write the corresponding vector in the kernel of $D_{n+1}(r)$ as $(v,w)$, split according to the first bit. Put $B=\langle u,w\rangle>0$. Define $X_i$ to flip bit $i$ of the smaller configuration, with $X_n=I$. For $0\le i\le n$ let

$$
 F_i=\sum_{x\in\{0,1\}^n} (-1)^{x_0+\cdots+x_{i-1}} u(x) v(X_i x).
$$

The [direction decomposition](FarSignSpin.lean) and the [two block equations](../turn/TurnPair.lean) give

$$
 \sum_{i=0}^n F_i=\langle\Gamma_n u,v\rangle,\qquad
 (r-t)\sum_{i=0}^n F_i=-rB.
$$

Starting at $(1,x)$ in the larger cube, flip adjacent pairs beginning at consecutive positions $0,1,\ldots,i$. The last move flips just the final bit when $i=n$. The endpoint is $(0,X_i x)$. Apply the [local ratio estimate](../logratio/README.md) along this path. For $0<c\le r$ one can take $C=\exp(35(1-(\log c)/3))$. For $1/8\le r$ one can also take $C=e^{35}$. The [path comparison](FarSignAdvance.lean) proves

$$
 v(X_i x)\le C^{i+1}w(x),\qquad |F_i|\le C^{i+1}B .
$$

Since $C\ge2$, the sum of these bounds is at most $2 C^N B$. This proves the [root separation](FarSignGap.lean)

$$
 r-t\ \ge\ \frac{r}{2C^N}.
$$

This becomes small enough as $N$ grows to allow summable increments.

## Sites at a growing distance

The [return theorem](FarSignRemote.lean) gives one fixed $C\ge2$ for the whole increasing sequence. Indeed its first root gives a positive lower bound $c$ for all later roots. Fix any $K\ge0$. Outside an exceptional set of sizes with finite sum of $1/N$, the root pair satisfies both nonpositive direction conditions and the [three strict inequalities](../turn/TurnRare.lean) with constant $K+2$. In particular

$$
 -\sum_{i=0}^n F_i>(K+2)N B .
$$

The [geometric estimate](FarSignGeometric.lean) bounds the total absolute contribution of sites with $C^{i+1}\le N$ by $2NB$. Thus there must be a site $i$ with

$$
 C^{i+1}>N,\qquad F_i<-KB .
$$

Equivalently $i+1>\log N/\log C$. The exceptional set can depend on $K$.

In particular, [single_of_sites](FarSignTest.lean) gives a sufficient condition. Choose any fixed integer $M$ and constant $K\ge0$. It suffices to prove $F_i\ge-KB$ for $M\le i\le n$ at all sufficiently large sizes for pairs satisfying the stated conditions. This allows any fixed initial segment of sites to be omitted. [single_of_remote_test](FarSignRemote.lean) allows a set of sizes of divergent harmonic sum and omission of all sites with $C^{i+1}\le N$, provided the test can be made for every $C\ge2$.

## Verification

The [audit](FarSignAudit.lean) checks the 25 new theorems. The [kernel replay](records/replay.log) checks 295 declarations in 26 modules, including the proofs for local amplitude ratios and the increasing sequence of roots. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/farsign/check.py
~~~
