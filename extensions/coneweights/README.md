# A weighted coefficient test for the inverse charge

[Energy comparison](ConeWeightsBound.lean) · [Bit operations](ConeWeightsStencil.lean) · [Weighted rows](ConeWeightsRows.lean) · [Kernel replay](records/replay.log)

A finite test using only two flips, an integer polynomial recurrence and row inequalities implies a comparison for **all real couplings** on that ring. For $N=n+3$ its conclusion is

$$
 \alpha^2 E_N(\beta)\le\beta^2 E_N(\alpha)
 \qquad(0<\alpha<\beta<1/2).
$$

[Lean proves](ConeWeightsBound.lean) both this implication and its consequence for the density if the test succeeds for arbitrarily large $N$. A [later Lean proof](../conelimit/README.md) rules out this hypothesis for the row test. The underlying energy comparison remains open.

## Classes and signs

Write an occupied site as one in the formulas below. This represents a zero in the Lean bit register. Only strings of odd weight are used. Give each such string $x$ a label $l(x)$, and write $r_i$ for the number of strings with label $i$. Require that all members of a class are rotations of the same representative. For example one can use singleton classes, or group whole rotation orbits.

A fermionic translation may introduce phases. The [translation proof](ConeWeightsTranslate.lean) uses its action on each diagonal spin to identify the unique nonzero entry in each row. Unitarity makes that entry have modulus one. Since the [ground doublet](../../Kitaev/GroundMomentum.lean) acquires a common phase, the absolute amplitudes agree on every class. The [sign rule and class construction](ConeWeightsClasses.lean) therefore give a nonzero ground vector $u=L v$ with $v_i\ge 0$. Here $L$ copies the coordinates to their classes, applies the alternating signs in the physical basis and sets the even sector to zero. For real $v,w$,

$$
 \operatorname{Re}\langle L v,L w\rangle=\sum_i r_i v_i w_i.
$$

Let $x^a$ toggle site $a$ and $p_a(x)=(-1)^{\sum_{i<a}x_i}$. Compute a matrix $A$ by requiring at **every** odd string

$$
 A_{l(x),k}=\sum_{a,b}
 p_a(x)p_b(x^a)\,(x^a)_{b-1}\,
 \mathbf{1}_{l((x^a)^b)=k}.
$$

Only $b-1$ uses cyclic indexing in this formula. The [gauge calculation](ConeWeightsFlip.lean) and [row theorem](ConeWeightsStencil.lean) prove $B Q_{1/2} L=L A$, with $B$ the sum of the linear Majoranas. Since $B^2=NI$, this implies $N Q_{1/2}L=B L A$.

## Recurrence and row inequalities

Choose a length $m$, real matrices $C_j$ and reals $d_j$ with

$$
 C_m=0,\quad A C_0=0,\quad A C_{j+1}+C_j=d_j I
 \quad (0\le j<m).
$$

Require $d_j\ge0$ and at least one $d_j>0$. With $C(t)=\sum_{j<m} t^j C_j$ and $D(t)=\sum_{j<m} t^{j+1}d_j$, the [telescoping identity](ConeWeightsPolynomial.lean) is

$$
 (A+tI) C(t)=D(t)I.
$$

For each $j<m$ set $S_{ik}=r_i(C_j)_{ik}+r_k(C_j)_{ki}$. The [row test](ConeWeightsRows.lean) asks for a symmetric matrix $Z$ and a positive vector $w$ satisfying

$$
 Z\le S\ \text{entrywise},\qquad Z_{ik}\le 0\ (i\ne k),\qquad Zw\ge 0.
$$

One may keep the diagonal of $S$ and replace every positive off-diagonal entry by zero. The weights $w$ may be different for each $j$. Indeed, summing the inequality $2v_iv_k\le (w_k/w_i)v_i^2+(w_i/w_k)v_k^2$ against the nonpositive off-diagonal terms gives

$$
 v^\top S v\ \ge\ v^\top Z v\ \ge\ \sum_i (Zw)_i v_i^2/w_i\ \ge\ 0
 \qquad(v\ge0).
$$

## Returning to the physical energy

For $t=N/(2\beta)-N>0$, the [endpoint identity](ConeWeightsResponse.lean) gives $(t+N)Q_\beta L=B L(A+tI)$. Thus

$$
 D(t) Q_\beta^{-1}B L v=(t+N)L C(t)v .
$$

The positive denominator and row bounds imply $\operatorname{Re}\langle u,Q_\beta^{-1}B u\rangle\ge0$ for the ground vector at $\alpha$. The [transport identity](../inversecone/InverseConeDefect.lean) now gives the stated energy comparison. The proof uses the inverse on a single ground direction and allows arbitrary signs outside the tested cone.

## Reproduction

From the B28 directory with the pinned Lean toolchain,

```sh
lake build Kitaev.Modulus Kitaev.GroundMomentum
lake env python3 -B extensions/coneweights/check.py
```

The [checker](check.py) builds three [inverse charge](../inversecone/README.md) dependencies and all eight new modules. It audits 30 theorems and replays 81 declarations in the eight modules. The theorem `valid_of_tables` lists the finite inputs. The Lean replay does not supply the tables at unbounded sizes.

## Finite results

The [GMP program](cone.cpp) passed the test on the full odd sector for $3\le N\le11$ and on rotation classes for $3\le N\le14$. It recomputes the row at every odd word, including all nonrepresentatives. See the [complete log](verification.log). These are external exact calculations. The Lean checker proves the general implication separately.

| Sites | Grouping | Dimension | Coefficients with a negative pair | Coefficients needing a nonconstant weight |
| ---: | --- | ---: | ---: | ---: |
| 10 | None | 512 | 509 | 0 |
| 11 | None | 1024 | 1021 | 164 |
| 12 | Rotation | 172 | 169 | 0 |
| 13 | Rotation | 316 | 313 | 3 |
| 14 | Rotation | 586 | 583 | 24 |

In the program $m$ is the dimension. Starting with $C_m=0$, choose the top coefficient $d_{m-1}=1$. At the remaining positive degrees $j<m$, use $d_{j-1}=\operatorname{tr}(A C_j)/(m-j)$ and check the division. In all cases set $C_{j-1}=d_{j-1}I-A C_j$. Finally verify $A C_0=0$. This prescription does not need a proof of a determinant formula.

Each negative pair in the log is an unordered off-diagonal pair of $S$, counted once per coefficient. The program starts $w$ with every component equal to $10^6$. If a weighted row sum of $Z$ is negative, it increases the corresponding component above the value needed to balance that row, then recomputes all row sums. Acceptance requires a simultaneous check with exact integers. This sufficient test can fail even when the quadratic form is nonnegative on all required vectors.

From this directory, with GMP development headers installed,

```sh
c++ -O3 -std=c++17 cone.cpp -lgmp -o cone
nice -n 10 ./cone -3 -4 -5 -6 -7 -8 -9 -10 -11 3 4 5 6 7 8 9 10 11 12 13 14 > result.log
cmp result.log verification.log
```

Negative arguments select the ungrouped sector. Positive arguments select rotation classes.
