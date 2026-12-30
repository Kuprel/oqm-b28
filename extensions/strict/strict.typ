#set document(date: none, title: "Zero density at 50000/106383 in the interacting Kitaev chain")
#let ink = rgb("#142f45")
#let sea = rgb("#006a63")
#let gray = rgb("#486071")
#let linecolor = rgb("#b9d2d0")
#let sans(body) = text(font: "Lato", body)
#let tag(body) = text(font: "Lato", fill: sea, weight: "bold", size: 9pt, tracking: 0.6pt, body)
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 22mm),
  header: context [
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr)
    #text(font: "Lato", fill: gray, size: 9pt)[First zero below 0.47 · Interacting Kitaev chain]
    #v(2pt)
    #line(length: 100%, stroke: 0.6pt + linecolor)
  ],
  footer: context [
    #line(length: 100%, stroke: 0.6pt + linecolor)
    #v(3pt)
    #text(font: "Lato", size: 9pt, fill: gray)[Zero density at 50000/106383 #h(1fr) #counter(page).display("1 / 1", both: true)]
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
#title[The first zero lies below 0.47]

#boxeq[
*Theorem.* Let $e(alpha)$ be the thermodynamic ground energy density of the periodic supersymmetric Kitaev chain. Write $p$ for its first zero on $[0,1/2]$. Then
$ e(50000/106383)=0, quad p <= 50000/106383 = 47/100 - 1/10638300. $
]
The proof uses a trial state at a single coupling. It makes no assumption on the number of transitions. Section numbers without a page reference refer to #emph[Renewal amplitudes for the Kitaev chain]. We also use the shift estimate of #emph[Zero density at 25/53] and the split correction of #emph[Zero density at 8/17].

= 1  /  The estimates

Set $epsilon=1/alpha-2=6383/50000$. The equation $G(W)=0$ of Section 2 determines trial amplitudes for all lengths from one even series $W$ with $W_lambda=epsilon/2$. Exponential summability gives a uniform bound on total trial energy. We use the weighted Hilbert spaces $H_r$ of Section 3.

#lab[Inverse.] At $a=1.0125$ and $b=1.01325$ we test $A_V=G'(V)$ at separate auxiliary series $V$ of orders 45 and 40. Products on both ends and a finite-rank correction give the four matrix tests below.

#lab[Change of derivative.] The common starting series $W_*$ has order 635. We normalize its initial row as in Section 13. Four estimates on a binary tree transfer the inverse bounds to this series, giving
$ norm(A_(W_*)^(-1))_a<=700, quad norm(A_(W_*)^(-1))_b<=350. $

#lab[Newton iteration.] We check $norm(G(W_*))_b<1.09 dot 10^(-8)$. Parity restricts the possible splits of a word. A weighted count of these splits and a bound on the two adjacent runs of zeros give convergence at $a>1$.

#lab[All sizes.] At this $epsilon$ the cut matrix $D_n(epsilon)$ on $n$ free bits is nonsingular and its signed ground eigenvalue is strictly negative for every $n>=0$, including $n=502$ (503 sites). A singular matrix or a nonnegative sign would give positive density by #raw("bulk_pos_of_root") or #raw("negative_of_zero") in #raw("Kitaev/Cut/Criterion.lean").

#pagebreak()
= 2  /  The multiplier

Use the length conjugation of Section 5 at $r=a,b$. The projection $D$ removes the empty word. Let $p_i,q_j$ be the multiplier series at the left and right, respectively, read inwards. Use $J_s$ for the following map on inputs $v$ of parity $s=±1$, including the empty coefficient,
$ (J_s v)_(i j)=sum_(t,u) p_i(t) q_j(u) v_(t bar(u)), quad sigma_i sigma_j=s, $
where $sigma$ denotes parity and the bar reverses a word. These maps are restrictions of $J_0$ in Section 11. Use $C$ for the $492 times 496$ real matrix in the data, with rows of odd parity and columns of even parity.
#boxeq[
$ M=D(Y ⋄ U+J_-^* C J_+ + J_+^* C^* J_-) D. $
]
The finite-rank terms are symmetric together. Each is built from outer products of exponentially summable series and satisfies the same damper estimate as in Section 6.

Write $Y_l=T_l(Y)$ and $U_r=T_r(U)$. Use $m=0.54$ at $a$ and $m=0.55$ at $b$. Use $P=1.48$ throughout. Take $d=0.15$ at $a$ and $d=0.01$ at $b$. Two storage inequalities for $U$ give $m I<=U_r<=P I$. On even inputs off the empty word the overlap estimate is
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
  inset: (x: 10pt,y: 6pt),
  fill: (x,y)=>if y==0 {rgb("#e1f1ed")} else if y==2 {rgb("#f0f5f8")},
  [$r$],[$beta$],[$gamma$],[$delta$],[$eta$],
  [1.0125],[0.32015],[0.009],[0.00014],[0.00068],
  [1.01325],[0.3105],[0.0165],[0.0002],[0.00112],
)
]
Let $cal(F)={0,00,11,011,101}$ in bit notation. The tests on the next three pages prove, for even $u$ off the empty word and odd $v$,
$ "Re" ⟨ M u,A'_1 u ⟩ &>=gamma m norm(u)^2, \ "Re" ⟨ M v,A'_(-1) v ⟩+sum_(w in cal(F)) abs((M v)_w)^2 &>=gamma m norm(v)^2. $
These hold first on finite support, then on the graph domain by length truncation. Real inequalities extend to complex inputs by taking real parts.

#lab[Implication.] Section 3 of the shift supplement applies with this $M$. For a unit even input $u$, put $k=norm(M u)>0$, $z=M u-U_r Y_l u$. Completing the square in the positive form $U_r^(-1)-I/P$ gives
$ "Re" ⟨ M u,Y_l u⟩ >= (k^2-k d)/P - d^2 (1/m - 1/P)/4. $
Hence, with $mu=gamma m-eta d^2(1/m - 1/P)/4>0$,
#boxeq[
$ ("Re" ⟨ M u,A_1 u⟩)/k >= 2 sqrt(mu eta/P) - eta d/P =: c_r. $
]
The same pairing bounds the finite Galerkin solutions by $1/c_r$ times the norm of their data. The odd estimate eliminates the residual of a weak limit as in Section 5, using symmetry of $M$ and the damper estimate on page 2. This proves $norm(A_V^(-1))_r<=1/c_r$.

#pagebreak()
= 4  /  Product series at both ends

Start with the 14 left and 22 right series in the shift supplement. Write $z=sum_(j>=0)r^(-j)x^j$. For each of the following pairs $(a_0,a_1)$, interpreted as the nearest binary64 values, use the two parity components
$ (0.719511,0.6520313802870226), quad (0.68145,0.5646688387896043), $
$ f_t(w)=bold(1)_(N_1(w) equiv t "(mod 2)") product_(i in w) a_i, quad t=0,1. $
Here $N_1(w)$ counts ones, and the product runs over positions with $x=0,y=1$. Since $a_0^2+a_1^2<1$, the length norms decay exponentially. Include $f_t,f_t y,z f_t$ for both pairs and both $t$ on each side. Include $z f_t y$ as well on the right. This gives 26 left and 38 right series.

#lab[Sections.] Let $D_i$ strip a final bit $i$. Write $⊕$ for addition modulo two and set $sigma=(-1)^t, h=(-1)^i, u=t ⊕ (1-i)$. Then $D_i f_t=a_i f_(t ⊕ i)$. For the charge $Q$ with virtual bit zero, the final bit can be flipped with sign $-sigma h$, and the preceding bit determines the extra weight. Thus
$ D_i Q f_t = a_i Q f_(t ⊕ i) - sigma h a_(1-i) (epsilon f_u+2 P_1 f_u). $
Here $P_1$ retains words ending in $y$. The virtual bit one adds twice the initial flip. For the reversed charge $J$ of Section 6 the last bit affects the flip immediately before it. With $X_e$ the final flip we get
$ D_i J f_t = a_i J f_(t ⊕ i)+2 i sigma h a_i X_e f_(t ⊕ i) +sigma epsilon a_(1-i) f_u. $
Use Section 11 for products, with $D_i(f g)=f D_i g+g(lambda)D_i f$.

#lab[Correlations.] Define $H(f)(u)=sum_w M_w f(w u)$ with the output matrices of Section 10. Splitting by the first bit of $w$ gives $H(f)=I f+sum_i M_i H(L_i^* f)$. For $f=f_t g$ the two equations have diagonal blocks $I-a_0 M_0$ and off-diagonals $-a_1 M_1$. The sections of $g$ enter for $t=0$. Stability and exponential decay justify the sums.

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


#lab[Finite check.] Restrict $X,Z_0,Z_1$ as in Section 10. Add $tau$ times the sum of squared constraints there. These squares vanish on genuine coordinates. The full dimensions and the orders after parity restriction are
#align(center)[
#table(
  columns: (auto,auto,auto,auto,auto,auto),
  align: center, stroke: none,
  inset: (x: 10pt,y: 6pt),
  fill: (x,y)=>if y==0 {rgb("#e1f1ed")} else if y==2 {rgb("#f0f5f8")},
  [$r$],[Left],[Right],[$tau$],[Even],[Odd],
  [1.0125],[217],[219],[5000],[71,280],[71,289],
  [1.01325],[212],[214],[5100],[68,052],[68,052],
)
]
The verifier tests each matrix after a diagonal shift of $6 dot 10^(-6)$, accounting for both assembly and factorization errors. Page 12 gives the arithmetic details.

#pagebreak()
= 7  /  Transporting the inverse

Represent $f=W_*-V$ by $f(w)=a_0 A_w b_0$ with 680 states at $a$ and 675 states at $b$. For the right estimate reverse the series by transposing and exchanging the endpoints. In each orientation write $T_i=r A_i$ and $q=(I-A_0)^(-1)b_0$. For finite input $u$ in conjugated coordinates grow a tree by prepending bits to $w$, starting at $lambda$. Use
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

Sum over a finite number of levels. For finitely supported input, beyond a fixed level only the homogeneous transitions $T_i$ on $X$ remain. The stability check of Section 13 at the radius in use for both series implies that the sum of the squared state norms at a level tends to zero exponentially. This holds also for transposed transitions by reversing all words in the sum of squared matrix norms. Hence the boundary terms vanish at infinity, and telescoping gives an output norm at most $d$ times the input norm. Density extends the estimate to all square-summable inputs.

#align(center)[
#table(
  columns: (auto,auto,auto,auto),
  align: center, stroke: none,
  inset: (x: 12pt,y: 6pt),
  fill: (x,y)=>if y==0 {rgb("#e1f1ed")} else if y==2 {rgb("#f0f5f8")},
  [$r$],[Left $d_l$],[Right $d_r$],[Inverse bound $M_r$],
  [1.0125],[0.00070],[0.00075],[700],
  [1.01325],[0.001095],[0.00115],[350],
)
]
In both rows $c_r$ on page 3 satisfies $c_r>d_l+d_r+1/M_r$. The Neumann series proves the inverse bounds on page 1. As in Section 4, interpolation bounds the common inverse at $r$ by $700 dot 2^(-t)$ with $t=log(r/a)/log(b/a)$. Concavity of the logarithm gives $t>=(r-a)/(b-a)$. Convexity gives $2^(-t)<=1-t/2$.

#refline[The verifier computes the residual independently from $W_*$ by the block representation and ball arithmetic in Section 13. Only the larger radius $b$ is needed for this estimate.]

#pagebreak()
= 9  /  Splits allowed by parity

For $a<=r<t<=b$ put $zeta=r/t$, $q=a/b$, $D_j=sum_(i=1)^(j+2)q^(2i)$ and $B=3.12$. On even series the quadratic term $N$ of Section 3 satisfies
#boxeq[
$ norm(N(u,v))_r <= B/sqrt(1-zeta^2) min{norm(u)_t norm(v)_r, norm(u)_r norm(v)_t}, $
$ norm(N(u,v))_r <= (0.613 B)/sqrt(1-zeta^2) norm(u)_t norm(v)_t. $
]
Each bound applies whenever its right side is finite. Center both run operators at $c=0.6$. This leaves the difference
$ u y ((epsilon S_l-2L_x-c I)v)-((2P+epsilon S_r-c I)u)y v $
unchanged. Write $T_s,H_s$ for the respective centered operators conjugated at $s$ by multiplying length $n$ by $s^n$.

#lab[One higher norm.] In the first term fix the output word. For each possible separator $y$ let $p,l$ be the lengths to its left and right, and $j$ the number of consecutive $x$'s immediately to its right. Only separators with even prefix parity contribute. Before the next valid separator there must be another $y$. Hence the intervals $[p,p+j+1]$ for the valid splits are disjoint. So are their reflections $[l-j,l+1]$.

Use weights $zeta^(2p) D_j$ if $u$ is at radius $t$, or $zeta^(2l) D_j$ if $v$ is at $t$. Each weight is bounded by the sum of $zeta^(2i)$ over the corresponding interval. Apply weighted Cauchy–Schwarz at the splits and sum over outputs. Division by the weights cancels the radius change, leaving separate squared norms of the two factors and weight $1/D_j$ on the output of $T_r$ or $T_t$, respectively. The separator costs $r$. Reflect the argument for $H_s$, using terminal runs on the left.

#lab[Both norms higher.] For output length $n>=1$ extract $zeta^(n-1)$, and use the weights $D_j$ alone. Their sum is at most $n+1$ by disjointness. Since $x exp(-x)<=1/exp(1)$ for $x>=0$,
$ (n+1) zeta^(2(n-1)) <= 1/(q^4 exp(1) (1-zeta^2)) < 0.613^2/(1-zeta^2). $

#pagebreak()
= 10  /  Norms on runs

Each run space is indexed by $j=0,1,dots$, with a fixed remainder empty or starting in $y$ for $T_s$ and the reflected convention for $H_s$. Let $L$ increase $j$ by one and $P_0$ project onto $j=0$. Put
$ Z=(I-L^* /s)^(-1), quad K_(i j)=s^(-abs(i-j)), quad k_s=epsilon^2/(1-s^(-2)). $
Then $T_s=epsilon Z-2s L-c I$ and $H_s=epsilon Z+2P_0-c I$. Since $Z+Z^*=K+I$ and $Z Z^*=K/(1-s^(-2))$, with $d=c(c-epsilon)$,
$ H_s H_s^* &= (k_s-c epsilon) K +d I+4(1+epsilon-c)P_0, \
 T_s T_s^* &= (k_s-c epsilon-2epsilon s^2)K +(d+(4+2epsilon)s^2)I \
 &quad -4s^2 P_0 +2c s(L+L^*). $
The combined coefficient of the diagonal part outside $K$ at $j=0$ for $T_s$ is $d+2epsilon s^2$. Also $K>=0$.

#lab[Positive vector test.] Majorize each expression by $A$ using $K$ at $a$, the positive part of its coefficient at $a$, and $b$ for the other terms, grouping the diagonal at zero first. This bounds the quadratic forms on taking absolute values of the input. Use $D="diag"(D_j)$. To prove $A<=h^2 D$ it suffices to find a positive vector $x$ with $A x<=h^2 D x$. Indeed, for finitely supported $v$, apply
$ 2abs(v_i v_j)<=v_i^2 x_j/x_i +v_j^2 x_i/x_j $
to each entry of the nonnegative symmetric matrix.

The checker takes $x$ constant from index 190. It checks the first 190 rows exactly. For all later rows use $D_(190)$, the geometric tail $x_(190)/(1-1/a)$ to the right including the diagonal, and the sum from earlier indices at row 190 plus $x_(190)/(a-1)$ to the left. For the left neighbor use the larger of $x_(189)$ and $x_(190)$, and for the right use $x_(190)$.

The rational tests give $h=1.518$ for $H_s$ and $1.554$ for $T_s$. Thus the norms of $D^(-1/2) H_s$ and $D^(-1/2) T_s$ are bounded by these numbers. Since $b(1.518+1.554)<3.12$, this proves page 9.

#pagebreak()
= 11  /  An exact zero

Put $M=700$, $C=37$. Use $r_j=a+(b-a)2^(-j)$, $W_0=W_*$, and solve
$ A_(W_j) u_j=-G(W_j), quad W_(j+1)=W_j+u_j $
at radius $r_j$. All corrections are even with zero empty coefficient. Define
$ x_j=M B C 2^(j/2) norm(u_j)_(r_j), quad m_j=1-2^(-j-2). $
By page 8 the starting inverse at $r_(j+1)$ has norm at most $M m_j$. Since $b^2<C^2 a(b-a)$, for $i<=j$,
$ (1-(r_(j+1)/r_i)^2)^(-1/2) <= C 2^(i/2) times cases(1 & i=j, 0.82 & i<j). $
Indeed $r_i-r_(j+1)$ is at least $(r_i-a)/2$, or $3(r_i-a)/4$ in the second case. Each correction changes the derivative by $N(u_i,dot)+N(dot,u_i)$. The first bound on page 9 controls the total change at $r_(j+1)$ by $2(x_j+0.82 sum_(i<j) x_i)/M$.

#lab[Iteration.] The initial inverse at $b$ has norm at most 350. The new residual is exactly $N(u_j,u_j)$. Apply the second bound on page 9, the Neumann series for the derivative and $sqrt(2) dot 0.613<0.868$ to get
#boxeq[
$ x_0 <= 700 dot 350 dot 3.12 dot 37 dot 1.09 dot 10^(-8) < 0.31, \
 x_(j+1) <= (0.868 m_j x_j^2)/(1-2 m_j(x_j+0.82 sum_(i<j)x_i)). $
]
The recurrence holds as long as its denominator is positive. Upper bounds for $x_0,dots,x_4$ are $0.31, 0.117, 0.030, 0.0026, 0.000022$. Thereafter these bounds halve by induction, keeping $sum x_i<0.46$ and the denominator above $0.08$.

The corrections converge absolutely in the summable norm at $a$ by Section 3. As in Section 4, closedness of $Q^+$ now gives an exact solution with the prescribed empty coefficient. Sections 1–2 give a uniform bound on the total trial energy for all lengths. Dividing by the number of sites proves the theorem.

#pagebreak()
= 12  /  Arithmetic checks

Use Section 13 for stability, the residual and the small matrix tests. The data are dyadic, all exact rational inverses or enclosures are checked, and the ball calculations use 192 bits. The large forms use the binary64 assumptions of Section 14 with unit roundoff $u=2^(-53)$.

#lab[Assembly.] There are at most 20 restricted tensor products and at most 4096 terms in total. Each has factors $x,y$ of size at most 96,000. Each entry of their rounded versions has magnitude below $10^7$, with conversion error bounded by $2^(-48)$ times the rounded magnitude plus $10^(-26)$. Write $T,R$ for the sums of $norm(x)_2 norm(y)_2$ on rounded tensor and rank terms respectively, using all entries. Restriction cannot increase Frobenius norm. The checker uses the assembly bound
$ 2 dot 10^(-9) + 3.5 dot 10^(-14) T + 8 dot 10^(-14) R. $
Each tensor term takes one multiplication and at most 23 additions including two grouped rank updates and the shift. For ranks, fused products are accumulated in chunks of 80 and summed in groups of 36 chunks, with at most two groups for 4096 terms. Thus a path uses at most 122 roundings. Counting conversions and a factor $sqrt(2)$ for reflecting the lower triangle gives the displayed coefficients with slack. Per product the absolute floor costs at most $2 dot 96000 dot 10^7 dot 10^(-26)$ before reflection. The additive allowance covers these costs, underflow and rounding the shift.

#lab[Independent Gram test.] Let $A$ be the shifted, rounded form. The upper triangle and a separate diagonal retain its entries. A proposed triangular factor $L$ occupies the lower triangle. For $L L^*$ a path has at most $80+36+34<160$ roundings. Write $d_i$ for the computed sum of absolute discrepancies in row $i$ and $w_i=sum_j abs(L_(i j))sum_k abs(L_(k j))$. As in Section 14 the symmetric error has norm at most
$ max_i (2d_i+4 dot 160 u w_i+10^(-90)). $
These factors cover the row sums and subtraction, including the summation across workers. The check rejects nonfinite values and factor entries of magnitude at least $10^(12)$. It requires 1.05 times the sum of the assembly and Gram bounds to be less than the shift. Since $L L^*>=0$, the original form is positive definite.
