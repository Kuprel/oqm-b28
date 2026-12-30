#set document(date: none, title: "Zero density at 25/53 in the interacting Kitaev chain")
#let ink = rgb("#142f45")
#let sea = rgb("#006a63")
#let gray = rgb("#486071")
#let linecolor = rgb("#b9d2d0")
#let sans(body) = text(font: "Lato", body)
#let tag(body) = text(font: "Lato", fill: sea, weight: "bold", size: 9pt, tracking: 0.6pt, body)
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 22mm),
  header: context [
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr)
    #text(font: "Lato", fill: gray, size: 9pt)[Shifted multiplier · Interacting Kitaev chain]
    #v(2pt)
    #line(length: 100%, stroke: 0.6pt + linecolor)
  ],
  footer: context [
    #line(length: 100%, stroke: 0.6pt + linecolor)
    #v(3pt)
    #text(font: "Lato", size: 9pt, fill: gray)[Zero density at 25/53 #h(1fr) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 12.6pt, fill: ink, lang: "en")
#set par(leading: 0.78em, spacing: 0.89em, justify: true)
#show heading: it => block(above: 14pt, below: 9pt, text(font: "Lato", size: 15pt, fill: sea, it.body))
#show math.equation.where(block: true): set block(above: 11pt, below: 11pt)
#let title(body) = block(above: 0pt, below: 13pt, text(font: "Lato", weight: "bold", size: 22pt, fill: ink, body))
#let boxeq(body) = block(width: 100%, fill: rgb("#eef6f5"), inset: (x: 12pt, y: 10pt),
  stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)

#let sm(body) = text(size: 10.4pt,body)
#let lab(x) = text(font: "Lato", fill: sea, size: 10pt, weight: "bold", x)
#let refline(x) = block(width: 100%, above: 9pt, inset: (y: 5pt), stroke: (top: 0.5pt + linecolor), text(fill: gray, size: 10pt, x))
#title[Zero density at 25/53]

#boxeq[
*Theorem.* The supersymmetric Kitaev chain has zero thermodynamic ground energy density at $alpha=25/53$. In particular its first zero $p$ satisfies
$ p<=25/53=0.4716981132 dots . $
]
This computer-assisted proof uses the trial amplitudes from #emph[Renewal amplitudes for the Kitaev chain] (the companion proof, cited below by section number). It covers a single coupling. The interval of zeros certified in Lean still starts at $125/262$.

= 1  /  The new estimate

Set $epsilon=3/25=1/alpha-2$. We need an even solution of the equation $G(W)=0$ of Section 2 with $W_lambda=epsilon/2$. It suffices that $W$ have square-summable length coefficients with weight $r^n$ at some $r>1$. Indeed the trial state built from blocks $x+y W y$ then has uniformly bounded total energy by Sections 1–2.

The difficulty is controlling the inverse of $G'$ on arbitrarily long words. Section 5 estimates a pairing of $A u$ with $M u$ for a symmetric multiplier $M$. Simply dividing the lower bound by the operator norm of $M$ can lose much of that estimate. Here we retain $norm(M u)$ in the calculation. A small shift in the operator being tested gives a second term proportional to $norm(M u)^2$. The two terms together control the ratio needed in the finite linear systems of Section 5.

#lab[Data.] The witness contains a small series $V$ of order 44 used to test invertibility and a starting series $W_*$ of order 460 used to estimate the residual. As in Sections 12–13 the data specify dyadic matrices, with an exact normalization of the row of $W_*$. Write $A_U=G'(U)$ acting from nonempty even words to odd words. We prove
$ norm(G(W_*))_(1.0155) < 2.3 dot 10^(-8), $
$ norm(A_(W_*)^(-1))_(1.0145)<=130, quad norm(A_(W_*)^(-1))_(1.0155)<=96. $

#refline[The two subscripts on the inverse norms denote the radii of the source and target spaces. All terminating decimals in this supplement denote exact rationals.]

#pagebreak()
= 2  /  Shifting the operator

Conjugate by $r^n$ at either radius, and use the notation of Sections 5–6. In particular $D$ removes the empty word, $s$ is the parity sign, and
$ A_s=D(Q^+ + L + s R)D, quad M=D(Y ⋄ U)D. $
Here $L,R$ use $V$. The operator $A_1$ is $A_V$ in these coordinates. Put $Y_l=T_l(Y)$ and $U_r=T_r(U)$. Define
$ A'_s=A_s-eta D Y_l D, quad
m=0.54, quad P=1.50, quad d=0.70. $
The capital $P$ in this supplement is a numerical upper bound on the right multiplier. The multiplier operators are bounded by exponential summability. The data prove
$ m I <= U_r <= P I, quad norm(Y_l U_r - Y ⋄ U) <= d. $
Since the three operators $Y_l,U_r,Y ⋄ U$ are symmetric, the same norm estimate holds for the reverse order $U_r Y_l$. For even $u$ off the empty word the two outputs are odd, so $norm(M u-U_r Y_l u)<=d norm(u)$.

#lab[The two tested forms.] Let $F={0,00,11,011,101}$. The inequalities in the next two sections are checked with the following parameters.
#align(center)[
#table(
  columns: (auto,auto,auto,auto,auto),
  align: center,
  stroke: none,
  inset: (x: 14pt,y: 6pt),
  fill: (x,y)=>if y==0 {rgb("#e1f1ed")} else if y==2 {rgb("#f0f5f8")},
  [$r$],[$beta$],[$gamma$],[$delta$],[$eta$],
  [1.0145],[0.356],[0.038],[0.002],[0.0033],
  [1.0155],[0.344],[0.047],[0.002],[0.0045],
)
]
For even $u$ off the empty word and odd $v$ the certificate gives
$ "Re" ⟨ M u,A'_1 u ⟩ &>=gamma m norm(u)^2, \
 "Re" ⟨ M v,A'_(-1) v ⟩+sum_(w in F) abs((M v)_w)^2 &>=gamma m norm(v)^2. $
As before, the forms are first checked on finite support and then extended by length truncation to the graph domain of $Q^+$. They also hold over the complex scalars by taking real parts.

#pagebreak()
= 3  /  Recovering the inverse bound

Take an even $u$ of norm one, off the empty word. Let $k=norm(M u)$, which is positive by the even estimate. Write $z=M u-U_r Y_l u$ and
$ B_0=U_r^(-1)-P^(-1) I, quad 0<=B_0<=(m^(-1)-P^(-1))I. $
Then $Y_l u=U_r^(-1)(M u-z)$. Completing the square gives
$ "Re" ⟨ M u,B_0(M u-z)⟩>=-⟨z,B_0 z⟩/4. $
It follows that
$ "Re" ⟨ M u,Y_l u⟩ >= (k^2-k d)/P - d^2 (1/m - 1/P)/4. $
Put $mu=gamma m-eta d^2(1/m - 1/P)/4$. This is positive for both rows. Restoring the shift and using the arithmetic-geometric mean inequality now yields
#boxeq[
$ ("Re" ⟨ M u,A_1 u⟩)/k &>= mu/k + eta k/P - eta d/P \
 &>= 2 sqrt(mu eta/P) - eta d/P =: c. $
]
In particular $A_1$ is bounded below by $c$. For the Galerkin systems of Section 5, testing the solution $u_N$ against itself gives $norm(u_N)<= norm(f)/c$ by this very same estimate. The limit thus has norm at most $norm(f)/c$.

For surjectivity let $g$ be the residual of the weak limit in Section 5, so $M g=0$ coefficientwise. With $T_t$ the exponential damper from that section, $norm(M T_t g)<=O(t)norm(T_t g)$. The bounded extra term in $A'_{-1}$ preserves $t norm(A'_{-1} T_t g)-->0$ because $sum_n norm(g_n)^2/(n+1)<infinity$. The odd inequality applied to $T_t g$ therefore forces $g=0$ by the same absorption argument. This proves $norm(A_V^(-1))<=1/c$.

#refline[The shift is only used to prove the inequalities. The Galerkin equation and the subsequent Newton iteration both use the original derivative.]

#pagebreak()
= 4  /  The modified left symbol

The list for $Y$ is unchanged from Section 7. For $U$ include all eight words of length three immediately after those of length at most two. This gives lists of sizes 14 and 22. Both are closed under taking final-bit sections. The right symbol $q_r$ is computed as before. Replace $q_l$ by $q'_l$ with
$ T_l(q'_l)=T_l(q_l)-eta Y_l^2. $

#lab[The square.] Write $p_w$ for the column of the 14 left series at word $w$, $p_(w i)=D_i p_w$, and $Y_(a b)=p_a^* C p_b$. Let
$ H=sum_w p_w p_w^*, quad Z_w=sum_(w=b t) sum_a p_(a t) Y_(a b). $
Splitting off the empty $t$ gives
$ Z_lambda=H C p_lambda, quad Z_(w i)=D_i Z_w+H C p_(w i). $
The symbol of $Y_l^2$ has entries
$ p_u^* C Z_v + Z_u^* C p_v - p_u^* C H C p_v. $
Indeed, in a pair of prefix substitutions with intermediate word starting in $a$, the second substitution can consume $a$ and a further word $t$. This gives the first term. Reversing the order by transposition accounts for a shorter second prefix. Equality of the two matched lengths occurs in both terms and is subtracted once.

#lab[The added coordinates.] Append $Z_w$ to the original left column, scaling each new coordinate by $6^(-j)$ if its series contains $j$ geometric factors. The recurrences above give the enlarged transitions. For the substitution crossing the right end in Section 10 the additional outputs $F_i$ are the 14 series $p_i$ (component $i$ of $p$), with inputs $-eta sum_j C_(i j)p_j$. Their joint representation has row $p_lambda^*$ and transitions $D_i^*$. The extra crossing coordinates are exactly $Z_w$ above. Thus the computation uses the enlarged list both for the one-sided inequality and when the two ends meet.

#pagebreak()
= 5  /  Storage and contact

Set $K=q'_l+beta Y$, $H=U+s q_r/beta$ as in Section 8, reusing $H$ now for the right symbol. Set $K'=K-gamma E$ and $H'=H-delta E$. The two main storage tests prove the inequalities of Section 9 for these symbols. As there, the odd case conjugates the right storage and its symbol by parity together.

The corrections from Section 8 are unchanged except for the extra crossing from the preceding page and the projection on odd inputs. For this projection the second empty coefficient must include
$ -eta ⟨ lambda,Y_l v⟩. $
This gives the added term in #raw("vacancy"). The five output squares are unchanged. The finite forms of Section 10 use 108 left and 114 right coordinates. After restricting parity the orders are 18,474 and 18,462. The multiplier of the vanishing squared constraints is 1,500. The checker subtracts $8.5 dot 10^(-5) I$ before applying the error tests in Section 14. There are fewer than 800 terms in each assembly.

#lab[Restoring the shifts.] The one-sided storage test implies $T_l(K)>=gamma I$. Conjugating by parity reverses $Y$ and preserves $q'_l$, so averaging gives $T_l(q'_l)>=gamma I$. Two smaller storage tests on the 22 right series give $m I<= U_r<=P I$. Restoring $gamma,delta$ in the product then contributes on a fixed parity at least
$ gamma U_r+delta T_l(q'_l)-gamma delta I >= gamma m I. $
This proves the two tested forms on page 2. The overlap bound on that page follows exactly as in Section 11 using the two lists of sizes 14 and 22.

#lab[Implementation.] The companion verifier supplies the word arithmetic, positivity checks, contact matrices and residual calculation. In this directory #raw("shifted.py") provides the augmented symbol and selects the four storage tests. The witness specifies the changes of basis and storage matrices. Each is checked against the actual symbol at the corresponding radius.

#pagebreak()
= 6  /  Closing the argument

Sections 12–13 apply with orders 44 and 460 and auxiliary radius $t=1.019$. The two changes of derivative and the residual are bounded by
$ norm(A_(W_*)-A_V)_(1.0145)&<0.004, \
 norm(A_(W_*)-A_V)_(1.0155)&<0.0045, \
 norm(G(W_*))_(1.0155)&<2.3 dot 10^(-8). $
The bound on the previous page and the reverse shift on page 3 give $c>0.01174$ and $c>0.01512$ respectively. Subtracting the perturbations from $c$ proves the two inverse estimates on page 1 by a Neumann series.

#lab[Constants for Newton iteration.] The common inverse of Section 4 is bounded by $M=130$ throughout $[1.0145,1.0155]$. Use $B=21.2$ and $C=32$ in that section. With $a=1.0145$ and $b=1.0155$ they satisfy
$ 2b + 2b^2 + 2 epsilon b^2/(a-1)<B, quad b^2/(a(b-a))<C^2. $
The first correction is made at $b$, so the tighter bound $M_b=96$ applies to that solve. In the notation of Section 4,
#boxeq[
$ x_0=M B C norm(u_0)_b <= M M_b B C norm(G(W_*))_b <0.2. $
]
The rest of the recurrence is unchanged. The corrections converge in the summable norm at $a$. The limit solves $G(W)=0$ with its prescribed empty coefficient. The end estimate of Section 2 proves zero density for the periodic chain and hence the stated upper bound.

#refline[Run #raw("verify.py") in this directory as described in the README. The verification record reports the two boundary tests at each radius, the derivative estimates and the residual bound.]
