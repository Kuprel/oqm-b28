#set document(date: none, title: "Zero density at 8/17 in the interacting Kitaev chain")
#let ink = rgb("#142f45")
#let sea = rgb("#006a63")
#let gray = rgb("#486071")
#let linecolor = rgb("#b9d2d0")
#let sans(body) = text(font: "Lato", body)
#let tag(body) = text(font: "Lato", fill: sea, weight: "bold", size: 9pt, tracking: 0.6pt, body)
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 22mm),
  header: context [
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr)
    #text(font: "Lato", fill: gray, size: 9pt)[Finite-rank correction · Interacting Kitaev chain]
    #v(2pt)
    #line(length: 100%, stroke: 0.6pt + linecolor)
  ],
  footer: context [
    #line(length: 100%, stroke: 0.6pt + linecolor)
    #v(3pt)
    #text(font: "Lato", size: 9pt, fill: gray)[Zero density at 8/17 #h(1fr) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 12.4pt, fill: ink, lang: "en")
#set par(leading: 0.78em, spacing: 0.89em, justify: true)
#show heading: it => block(above: 14pt, below: 9pt, text(font: "Lato", size: 15pt, fill: sea, it.body))
#show math.equation.where(block: true): set block(above: 11pt, below: 11pt)
#let title(body) = block(above: 0pt, below: 13pt, text(font: "Lato", weight: "bold", size: 22pt, fill: ink, body))
#let boxeq(body) = block(width: 100%, fill: rgb("#eef6f5"), inset: (x: 12pt, y: 10pt),
  stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)

#let sm(body) = text(size: 10.4pt,body)
#let lab(x) = text(font: "Lato", fill: sea, size: 10pt, weight: "bold", x)
#let refline(x) = block(width: 100%, above: 9pt, inset: (y: 5pt), stroke: (top: 0.5pt + linecolor), text(fill: gray, size: 10pt, x))
#title[Zero density at 8/17]

#boxeq[
*Theorem.* At $alpha=8/17$ the periodic supersymmetric Kitaev chain has zero thermodynamic ground energy density. In particular its first zero satisfies
$ p<=8/17=0.47058823529 dots . $
]
We use #emph[Renewal amplitudes for the Kitaev chain] (cited by section number) and the shift estimate of #emph[Zero density at 25/53] (cited as the shift supplement). This proof gives one point. It does not assume monotonicity or exclude further zeros below this point.

= 1  /  The three estimates

Set $epsilon=1/alpha-2=1/8$. The renewal equation $G(W)=0$ of Section 2 determines trial amplitudes for all lengths from a single even series $W$ with $W_lambda=epsilon/2$. Exponential summability of this series gives a uniform bound on the total trial energy. Throughout, all radii refer to the weighted Hilbert spaces $H_r$ of Section 3.

#lab[Inverse.] A series $V$ of order 30 is small enough for a two-ended test of $A_V=G'(V)$. We enlarge the right multiplier by products of single-bit amplitudes and add a symmetric finite-rank correction to the test. This controls the cases where the two ends interact.

#lab[Perturbation.] For the starting series $W_*$ of order 425, normalize its initial row as in Section 13. We bound $A_(W_*)-A_V$ by two quadratic inequalities on a binary tree. Together with the inverse estimate this gives
$ norm(A_(W_*)^(-1))_a<=180, quad norm(A_(W_*)^(-1))_b<=140, $
where $a=1.01375$ and $b=1.0145$.

#lab[Newton iteration.] The residual satisfies $norm(G(W_*))_b<3.9 dot 10^(-8)$. We sharpen the quadratic estimate by counting the possible positions of a separating $y$ and the runs of $x$ adjacent to it. The resulting iteration converges at radius $a>1$.

#pagebreak()
= 2  /  The multiplier

Use the length conjugation of Section 5 at $r=a,b$. The projection $D$ removes the empty word. Let $p_i,q_j$ be the multiplier series at the left and right, respectively, read inwards. Use $J_s$ for the following map on inputs $v$ of parity $s=±1$, including the empty coefficient,
$ (J_s v)_(i j)=sum_(t,u) p_i(t) q_j(u) v_(t bar(u)), quad sigma_i sigma_j=s, $
where $sigma$ denotes parity and the bar reverses a word. These maps are restrictions of $J_0$ in Section 11. Use $C$ for the $236 times 240$ real matrix in the data, with rows of odd parity and columns of even parity.
#boxeq[
$ M=D(Y ⋄ U+J_-^* C J_+ + J_+^* C^* J_-) D. $
]
The finite-rank terms are symmetric together. Each is built from outer products of exponentially summable series and satisfies the same damper estimate as in Section 6.

Write $Y_l=T_l(Y)$ and $U_r=T_r(U)$. We use $m=0.62$, $P=1.51$, $d=0.8$. Two storage inequalities for $U$ give $m I<=U_r<=P I$. On even inputs off the empty word the overlap estimate is
$ norm(M v-U_r Y_l v)<=d norm(v). $
Indeed $Y_l U_r-Y ⋄ U=J_0^* O J_0$ by Section 11. Transposition gives the opposite order, so the error for these inputs is $J_-^* B J_+$, with $B=C-(O^*)_(-,+)$. Set $E=J_+ J_+^*+10^(-6) I$, $F=J_- J_-^*+10^(-6) I$. The checker builds both by summing over two splits of the same word. It verifies
$ d^2 E-(B E)^* F (B E)>0. $
Thus $norm(F^(1/2) B E^(1/2))<d$. Both $F^(-1/2)J_-$ and $E^(-1/2)J_+$ are contractions, proving the estimate.

#refline[The order of the pairs in each parity is lexicographic in their indices in #raw("mult_basis"). Entries of the supplied arrays are exact dyadics. Decimal bounds in this argument are exact rationals.]

#pagebreak()
= 3  /  The two parity tests

For the real operators $A_s=D(Q^+ +L+s R)D$ of Section 5 using $V$, put $A'_s=A_s-eta D Y_l D$. Here $A_1=A_V$ in the conjugated coordinates. The two tests use the following parameters.
#align(center)[
#table(
  columns: (auto,auto,auto,auto,auto),
  align: center, stroke: none,
  inset: (x: 14pt,y: 6pt),
  fill: (x,y)=>if y==0 {rgb("#e1f1ed")} else if y==2 {rgb("#f0f5f8")},
  [$r$],[$beta$],[$gamma$],[$delta$],[$eta$],
  [1.01375],[0.314],[0.027],[0.001],[0.002],
  [1.0145],[0.302],[0.033],[0.001],[0.0025],
)
]
Let $cal(F)={0,00,11,011,101}$ in bit notation. The tests on the next three pages prove, for even $u$ off the empty word and odd $v$,
$ "Re" ⟨ M u,A'_1 u ⟩ &>=gamma m norm(u)^2, \ "Re" ⟨ M v,A'_(-1) v ⟩+sum_(w in cal(F)) abs((M v)_w)^2 &>=gamma m norm(v)^2. $
These hold first on finite support, then on the graph domain by length truncation. Real inequalities extend to complex inputs by taking real parts.

#lab[Implication.] Section 3 of the shift supplement applies with this $M$. For a unit even input $u$, put $k=norm(M u)>0$, $z=M u-U_r Y_l u$. Completing the square in the positive form $U_r^(-1)-I/P$ gives
$ "Re" ⟨ M u,Y_l u⟩ >= (k^2-k d)/P - d^2 (1/m - 1/P)/4. $
Hence, with $mu=gamma m-eta d^2(1/m - 1/P)/4>0$,
#boxeq[
$ ("Re" ⟨ M u,A_1 u⟩)/k >= 2 sqrt(mu eta/P) - eta d/P =: c. $
]
The same pairing bounds the finite Galerkin solutions by $1/c$ times the norm of their data. The odd estimate eliminates the residual of a weak limit as in Section 5, using symmetry of $M$ and the damper estimate on page 2. This proves $norm(A_V^(-1))_r<=1/c$.

#pagebreak()
= 4  /  Right product series

The lists start with the 14 left and 22 right series in the shift supplement. Put $z=sum_(j>=0)r^(-j)x^j$. For each of the following pairs $(a_0,a_1)$, interpreted here as the nearest binary64 values, use the two parity components of a product series,
$ (0.719511,0.6520313802870226), quad (0.68145,0.5646688387896043), $
$ f_t(w)=bold(1)_(N_1(w) equiv t "(mod 2)") product_(i in w) a_i, quad t=0,1. $
Here $N_1(w)$ counts the ones, and the product is over positions with $x=0,y=1$. Since $a_0^2+a_1^2<1$, the length norms decay exponentially. Append $f_t,f_t y,z f_t$ for each pair and each $t$ to the right list, giving 34 series.

#lab[Sections.] Let $D_i$ strip a final bit $i$. Write $t ⊕ i$ for addition modulo two. We have $D_i f_t=a_i f_(t ⊕ i)$. For the reversed charge $J$ of Section 6, put $sigma=(-1)^t$ and $h=(-1)^i$. Then
$ D_i J f_t &= a_i J f_(t ⊕ i) +2 i sigma h a_i X_e f_(t ⊕ i) \ &quad +sigma epsilon a_(1-i) f_(t ⊕ (1-i)). $
In fact a flip strictly before the last bit uses the charge of the shortened word, with the additional neighbor term at the penultimate bit. A flip of the last bit uses the sign of the whole input. These are precisely the three terms. Section 11 handles products, with $D_i(f g)=f D_i g+g(lambda)D_i f$.

#lab[Correlations.] For a series $f$ define $H(f)(u)=sum_w M_w f(w u)$ using the output matrices of Section 10. Splitting off the initial bit of $w$ gives $H(f)=I f+sum_i M_i H(L_i^* f)$. With $f=f_t g$, the two equations for $t=0,1$ have diagonal blocks $I-a_0 M_0$ and off-diagonal blocks $-a_1 M_1$. The remaining terms come from the sections of $g$ when $t=0$. The code solves these equations exactly. Exponential decay of the sections and the stable transitions justifies the sums.

#pagebreak()
= 5  /  The correction at a split

Use $p ⊠ q=sum_(t,u)p(t)q(u)|t bar(u)⟩$ for two series. The new terms in the pairing on parity $s$ equal
$ "Re" ⟨ C_s J_s v, J_(-s) A'_s v⟩, quad C_+=C, quad C_-=C^*. $
It suffices to express each entry of the second vector as a linear functional of the all-split coordinates $X$ in Section 10. Test against $p_i ⊠ q_j$, with $sigma_i sigma_j=-s$.

#lab[Within either end.] Write the left substitutions of $L-eta Y_l$ in the form $sum_h L_(F_h) L_(g_h)^*$ of Section 7. Use the corresponding right representation of $R$ in reversed coordinates, before multiplying by $s$. Form the two lists
$ B_i=Q^+ p_i+sum_h g_h [F_h,p_i], quad
  H_j=-J q_j+sum_h g_h [F_h,q_j]. $
In each sum the factors belong to that end. By the same charge rule as for adjacent ends in Section 8, the contribution to the test vector is
$ B_i ⊠ q_j + s p_i ⊠ H_j -2s ((I-P_0)p_i) ⊠ (sigma_j X_e q_j). $
This includes equality when a substitution consumes exactly one end. The left shift contributes $-eta Z$ to the list $B$, with $Z$ as in Section 4 of the shift supplement.

#lab[Across the split.] When stripping on the left consumes all of $t$ and a further nonempty $w$ from the opposite end, add
$ sum_(h,t,u,w!=lambda) p_i(t) F_h(t w) q_j(u bar(w)) |g_h bar(u)⟩. $
Here only $w$ must be nonempty. Add the reflected expression for the right end with coefficient $s$. In #raw("end") the row $sum_t p_i(t) a M_t$ is stored in #raw("inj"). Contract it against the geometric sum of Section 10 for $w!=lambda$ and use $q(u bar(w))=B_w q(u)$. This gives exactly the displayed sum. The added shift uses the left coordinate Gram matrix in this row, with the rescaling of the shift supplement.

#pagebreak()
= 6  /  The finite forms

#lab[Projection.] For odd inputs subtract from each scalar test on page 5 the number
$ p_i(lambda)q_j(lambda) ⟨lambda,(Q^+ + L - R - eta Y_l)v⟩. $
This is the term #raw("vacancy") from the shift supplement. The same projection applies to the original part of $M$. For the five squares use the full $M$. On a nonempty even word $w$ the added output on odd $v$ is $⟨ C J_+ |w⟩,J_- v⟩$, evaluated in #raw("additional").

#lab[Storage.] The original part of $M$ is treated by Sections 7–10 with the shift of the left symbol. Put $K=q'_l+beta Y$, $H=U+s q_r/beta$. Test the storage inequalities for $K-gamma E$ and $H-delta E$ with $E=lambda lambda^*$, conjugating the right side by parity for $s=-1$. The test for $K$ and parity averaging give $T_l(q'_l)>=gamma I$. Restoring the two subtracted terms on parity $s$ contributes at least
$ gamma U_r + delta T_l(q'_l)- gamma delta I >= gamma m I. $
This proves the required lower bounds if the remaining forms including the corrections are nonnegative.

#lab[Finite check.] There are 94 left and 184 right coordinates. Restrict $X,Z_0,Z_1$ as in Section 10, adding 1250 times the squared constraints there. Both matrices have order 25,944. The verifier subtracts $1.1 dot 10^(-5) I$ and tests strict positivity. The assembly estimate of Section 14 still applies. There are fewer than 2,000 terms. One multiplication and up to 2,001 additions cost a relative factor below $2.3 dot 10^(-13)$ on the sum of absolute products. Including conversions and reflection still gives the coefficient $10^(-12)$ and additive allowance $10^(-9)$ there.

#lab[Gram check.] Each dot product is accumulated by fused multiply-adds in groups of at most 192, then summed across groups. Even for 60,000 rows there are at most 313 partial sums. Thus each path has fewer than 512 roundings, and the error test of Section 14 uses $4 dot 512 u w_i$ in place of $4 n u w_i$. Row sums and the final subtraction are covered by the same slack as there.

#pagebreak()
= 7  /  Transporting the inverse

Represent $f=W_*-V$ by $f(w)=a_0 A_w b_0$ with 455 states. For the right estimate reverse the series by transposing and exchanging the endpoints. In each orientation write $T_i=r A_i$ and $q=(I-A_0)^(-1)b_0$. For finite input $u$ in conjugated coordinates grow a tree by prepending bits to $w$, starting at $lambda$. Use
$ s_w=sum_(k>=0)r^(-k)u_(x^k w), quad u_w=s_w-s_(x w)/r. $
Write $s,t,z$ for $s_w,s_(x w),s_(y w)$ at one vertex and $u=s-t/r$ there. In the following updates the last coordinate of the state is $s$, and its values at the two children are $t,z$ respectively. All other coordinates start at zero.

#lab[Left.] Use state $(X,h,j,s)$ and output $a_0 X-2r(a_0 b_0)h$. The two children are
$ x &: (T_0 X,0,u,t), \
  y &: (T_1 X+epsilon r (b_0 s-q u)-2r T_1 b_0 h-2r^2 b_0 j,u,0,z). $
#lab[Right.] Let $i=1$ if $w$ starts with $y$, otherwise $i=0$. Use state $(X,h,s)$, output $a_0 X$ and children
$ x &: (T_0 X-2r^2 b_0 h,0,t), \
  y &: (T_1 X+epsilon r (q u-b_0 s)-2 i r b_0 u,u,z). $

#lab[Identification.] Prepending a bit multiplies an existing contribution by $T_i$ for that bit. Thus $b_0 s$ inserts the series $f$ after summing the stripped zeros and $q u$ sums them on $f$ itself. On the left, $h$ remembers an input one $y$ earlier. Its immediate output and its injection through $T_1 b_0$ retain exactly the empty word and words ending in $y$ in $f$. The variable $j$ delays the input by $x$ for the $y x$ term. On the right $i$ implements the end projection and $h$ delays by $y$ for the reversed $x y$ term. This reproduces the two operator differences in Section 5.

#pagebreak()
= 8  /  Bounding the tree outputs

Use a real quadratic form $S$ on the left state, and $S_i$ on the right state, with $i$ from page 7. In formulas write $S_0=S_1=S$ on the left. If $v$ is the state and $v_x,v_y$ its children, the verifier checks for all values of the state and of the two free scalars $t,z$ that
#boxeq[
$ d^2 abs(u)^2-abs("output")^2 + S_i(v)-S_0(v_x)-S_1(v_y) >=0. $
]
Here $d$ is a gain bound local to this page. The matrices of these inequalities are tested by a square congruence to strict diagonal dominance in ball arithmetic. The coefficient of $s^2$ in $S_0$ is negative. Thus the value at the root is nonpositive.

Sum over a finite number of levels. For finitely supported input, beyond a fixed level only the homogeneous transitions $T_i$ on $X$ remain. Section 13's stability check at $b$ for each of the two series implies that the sum of the squared state norms at a level tends to zero exponentially. This holds also for transposed transitions by reversing all words in the sum of squared matrix norms. Hence the boundary terms vanish at infinity, and telescoping gives an output norm at most $d$ times the input norm. Density extends the estimate to all square-summable inputs.

#align(center)[
#table(
  columns: (auto,auto,auto,auto),
  align: center, stroke: none,
  inset: (x: 12pt,y: 6pt),
  fill: (x,y)=>if y==0 {rgb("#e1f1ed")} else if y==2 {rgb("#f0f5f8")},
  [$r$],[Left $d_l$],[Right $d_r$],[Inverse bound $M_r$],
  [1.01375],[0.00122],[0.00134],[180],
  [1.0145],[0.00132],[0.00158],[140],
)
]
In both rows $c$ on page 3 satisfies $c>d_l+d_r+1/M_r$. The Neumann series proves the inverse bounds on page 1. As in Section 4 the common inverse has norm at most $M=180$ throughout $[a,b]$ by interpolation.

#refline[The verifier computes the residual independently from $W_*$ by the block representation and ball arithmetic in Section 13. Only the larger radius $b$ is needed for this estimate.]

#pagebreak()
= 9  /  A sharper quadratic estimate

For $a<=r<t<=b$ put $zeta=r/t$, $q=a/b$, $D_j=sum_(i=0)^j q^(2i)$. With the quadratic term $N$ of Section 3 we claim both bounds
#boxeq[
$ norm(N(u,v))_r <= B/sqrt(1-zeta^2)
 min{norm(u)_t norm(v)_r, norm(u)_r norm(v)_t}, quad B=4.85. $
]
The two bounds hold separately whenever their respective right sides are finite. Conjugating by $s^n$ at a radius $s$ turns $epsilon S_l-2 L_x$ and $2 P+epsilon S_r$ into
$ T_s=epsilon (I-L_x^* /s)^(-1)-2 s L_x, quad
 H_s=2P+epsilon (I-R_x^* /s)^(-1). $
Here $P$ retains the empty word and words ending in $y$. Group $N$ as $u y ((epsilon S_l-2L_x)v)-((2P+epsilon S_r)u)y v$.

#lab[Separating the splits.] For the first term, fix the output word. At each possible separator $y$ let $p,l$ be the lengths to its left and right, and $j$ the number of consecutive $x$'s immediately to its right. Use weights $zeta^(2p)D_j$ if $u$ is at radius $t$, or $zeta^(2l)D_j$ if $v$ is at radius $t$. Each family sums to at most $(1-zeta^2)^(-1)$. In the first case bound by geometric sums on the disjoint integer intervals $[p,p+j]$, in the second on $[l-j,l]$.

Apply weighted Cauchy–Schwarz to the splits. After division by the weights and summation over all outputs the two factors separate. For instance when $v$ is at $t$ the resulting bound is
$ r/sqrt(1-zeta^2) norm(u)_r norm(D^(-1/2) T_t v')_2, $
where $v'$ is the conjugated input and $D$ is diagonal with entries $D_j$ on the initial runs. The other placement uses $T_r$. Reflecting the argument for $H_s$ uses the terminal runs of the left factor.

#pagebreak()
= 10  /  Norms on runs

Each run space is indexed by $j=0,1,dots$, with fixed remainder empty or starting in $y$ for $T_s$, and the reflected convention for $H_s$. Let $P_0$ here denote projection onto $j=0$. Put $K_(i j)=s^(-abs(i-j))$, $k_s=epsilon^2/(1-s^(-2))$. Multiplication of the triangular geometric sums gives
$ T_s T_s^* &=(k_s-2 epsilon s^2) K +(4+2epsilon)s^2 I-4s^2 P_0, \
 H_s H_s^* &= k_s K + 4(1+epsilon)P_0. $
In particular $K>=0$ from the product of the geometric sum with its transpose.

#lab[Schur estimate.] Apply the Schur test to $D^(-1/2)K D^(-1/2)$ with weights $D_i^(-1/2)$. Its norm is at most the supremum over $i$ of $sum_j a^(-abs(i-j))/D_j$. Bernoulli's inequality applied to $(q^(-2))^(j+1)$ gives
$ 1/D_j <= 1/(j+1)+1-q^2. $
Use the first 200 terms for the first summand and bound the rest by a geometric sum. The finite part is largest at some $i<200$. An upper bound is therefore
$ h=max_(0<=i<200) sum_(j=0)^199 a^(-abs(i-j))/(j+1)
   +(1/201+1-q^2)(a+1)/(a-1). $

#lab[Uniform constants.] Put $k=k_a$. Rational arithmetic gives
$ k h+4(1+epsilon) &<2.76^2, \
 max(k-2epsilon a^2,0)h+(4+2epsilon)b^2/(1+q^2)&<1.99^2. $
For the second line the diagonal term at $j=0$ is only $2 epsilon s^2$, bounded by the same diagonal estimate. The other indices have $D_j>=1+q^2$. Thus the weighted output norms of $H_s,T_s$ are bounded by $2.76,1.99$, respectively. Since $b(2.76+1.99)<4.85$, this proves page 9.

#pagebreak()
= 11  /  An exact zero

At the larger radius $b$, the verified residual of the normalized series is
$ norm(G(W_*))_b < 3.9 dot 10^(-8). $
Use the radii and corrections of Section 4,
$ r_j=a+(b-a)2^(-j), quad W_0=W_*, \
 A_(W_j) u_j=-G(W_j), quad W_(j+1)=W_j+u_j. $
Take $C=37$, so $b^2/(a(b-a))<C^2$. The loss factor on page 9 from $r_i$ to any $r_(j+1)$ with $i<=j$ is at most $C 2^(i/2)$, excluding $B$. With $M=180$ define
$ x_j=M B C 2^(j/2) norm(u_j)_(r_j), quad s_j=sum_(i=0)^j x_i. $
The derivative change caused by $u_i$ is $N(u_i,dot)+N(dot,u_i)$. The two bounds on page 9 give a total change from $A_(W_*)$ at radius $r_(j+1)$ at most $2s_j/M$. At the first solve the inverse bound is only 140. It follows that
#boxeq[
$ x_0 <= 180 dot 140 dot 4.85 dot 37 dot 3.9 dot 10^(-8)<0.2, \
 x_(j+1)<=sqrt(2)x_j^2/(1-2s_j). $
]
The recurrence follows as long as $2s_j<1$ since the new residual is $N(u_j,u_j)$. The bounds $0.2,0.095,0.032,0.0043,0.0001$ and then successive halvings keep $s_j<1/3$.

The corrections converge absolutely in the summable norm at $a$ by Section 3. Closedness of $Q^+$ now gives an exact solution with the prescribed empty coefficient, as in Section 4. Sections 1–2 yield uniformly bounded total trial energy for the periodic chain and hence the asserted zero density.

#refline[Run #raw("verify.py") as described in the README. It checks the data, the rational constants, all four boundary forms, the changes of derivative and the residual.]
