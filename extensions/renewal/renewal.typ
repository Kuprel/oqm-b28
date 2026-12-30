#set document(date: none, title: "Renewal amplitudes for the interacting Kitaev chain")
#let ink = rgb("#142f45")
#let sea = rgb("#006a63")
#let gray = rgb("#486071")
#let linecolor = rgb("#b9d2d0")
#let sans(body) = text(font: "Lato", body)
#let tag(body) = text(font: "Lato", fill: sea, weight: "bold", size: 9pt, tracking: 0.6pt, body)
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 22mm),
  header: context [
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr)
    #text(font: "Lato", fill: gray, size: 9pt)[Renewal amplitudes · Interacting Kitaev chain]
    #v(2pt)
    #line(length: 100%, stroke: 0.6pt + linecolor)
  ],
  footer: context [
    #line(length: 100%, stroke: 0.6pt + linecolor)
    #v(3pt)
    #text(font: "Lato", size: 9pt, fill: gray)[Zero density at 125/264 #h(1fr) #counter(page).display("1 / 1", both: true)]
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
#title[Renewal amplitudes for the Kitaev chain]

#boxeq[
*Theorem.* The periodic supersymmetric Kitaev chain has zero limiting ground energy per site at $alpha=125/264$. Its first zero $p$ satisfies
$ p<=125/264=0.47348484 dots . $
]
This is a computer-assisted proof at one coupling. It uses the periodic charge of the accompanying paper and a separate certificate in this directory. The earlier Lean proof gives the whole interval $[125/262,1/2]$. Whether every coupling between the two endpoints has zero density remains open.

= 1  /  Trial states of bounded energy

Write $epsilon=1/alpha-2=14/125$. On length $n$ bit strings let $Q$ flip bit $i$ with coefficient
$ (-1)^(sum_(j<i)x_j) (epsilon+2x_(i-1)), quad 0<=i<n, quad x_(-1)=0. $
Write $Q^+$ for the same rule with virtual bit $x_(-1)=1$. Both kill the empty word $lambda$. They preserve length, are symmetric, and exchange the two parities of the count of ones. Their norms are at most $(2+epsilon)sqrt(3n)$ since terms at distance two or more anticommute.

For clarity, with $P_j=product_(i<j) Z_i$, the periodic Hamiltonian is half the square of
$ (1-alpha) sum_(j=0)^(n-1) P_j X_j+alpha sum_(j=1)^(n-1) P_(j-1) X_j+alpha X_0 Z_(n-1). $
Conjugate first by the product of all $X_i$ and then by the product of $Z_i$ at odd sites. After division by $alpha$ the charge becomes $Q+X_0(I-Z_(n-1))$. The correction has norm two. Thus it suffices to find nonzero $Psi_n$ with $norm(Q Psi_n)/norm(Psi_n)$ uniformly bounded. Nonnegativity and the variational principle then give the theorem for the density.

#lab[Construction.] Let $x,y$ be the one-bit words $0,1$. Products of series are concatenations with summation over splits. For an even series $W$ set
$ A=x+y W y, quad Psi=sum_(j>=0) A^j. $
These are formal products, finite at each length. The component $Psi_n$ starts with $x Psi_(n-1)$ on words starting with zero, so its Euclidean norm is nondecreasing from $norm(Psi_0)=1$. We will solve for $W$ so that $Q Psi$ consists only of two end terms.
#pagebreak()
= 2  /  The equation for a single block

Let $L_f,R_f$ prepend and append $f$. Stars denote transposes in the unweighted word basis. Write $P$ for the projection onto the empty word and words ending in $y$. Define
$ S_l=sum_(k>=0)(L_x^*)^k, quad S_r=sum_(k>=0)(R_x^*)^k, quad b=S_l W, quad c=2P W+epsilon S_r W. $
We require $W_lambda=epsilon/2$ and the odd series
$ G(W) = Q^+ W + R_y^* c -2W y - epsilon L_y^* b
  +epsilon W y b - c y W -2W y x W $
to vanish. Each term is well defined for our exponentially summable solution.

#lab[Derivation.] For an even left factor $U$, flipping a bit in $U V$ gives
$ Q(U V)=(Q U)V+U(Q V)+2(P_1 U)(X V), $
where $P_1$ keeps nonempty words ending in $y$ and $X$ toggles the first bit, killing $lambda$. The last term accounts for the change of virtual bit. Apply this to $Psi=lambda+A Psi$ and use $X Psi=(y+x W y)Psi$. Direct expansion gives $Q Psi=Psi F Psi$ with
$ F = epsilon y + epsilon x W y - y(Q^+ W)y - y (epsilon W+2P W)x
+ 2 y W y y + 2y W y x W y. $
Set $B=-epsilon b y$ and $C=-y c$. The two identities
$ (lambda-x)b=b_lambda lambda+y L_y^* b-x W, $
$ c(lambda-x)=c_lambda lambda+(R_y^* c)y-(epsilon W+2P W)x $
follow by stripping one zero. As $c_lambda-epsilon b_lambda=2W_lambda$, substitution gives
$ F-(lambda-A) B + C(lambda-A) = (epsilon-2W_lambda)y-y G(W)y. $
Consequently the required solution gives $Q Psi=B Psi-Psi C$.

#lab[End estimate.] Length-$j$ components are denoted with subscripts. Concatenation at a fixed split is a tensor product, so
$ norm(Q Psi_n) <= norm(Psi_n) sum_(j>=0)(norm(B_j)+norm(C_j)). $
The sum is finite by the next section. There is no need to estimate the growth of the normalization of $Psi_n$.

#refline[Only the even coefficients of $W$ at nonempty words have to be solved for. The empty coefficient is prescribed. In particular the derivative acts between spaces of opposite parity with the empty word removed.]
#pagebreak()
= 3  /  Spaces and the finite certificate

For $r>1$ use the norms
$ norm(v)_r^2=sum_(n>=0)r^(2n) norm(v_n)^2, quad
  norm(v)_(r,1)=sum_(n>=0)r^n norm(v_n). $
Write $H_r$ for the first Hilbert space. The shifts stripping one bit have norm at most $1/r$ in either norm, so $S_l,S_r$ have norm at most $r/(r-1)$. In subscripts on operators, $l,r$ denote the two ends. In norms $r$ is a radius. For $t>r$, Cauchy–Schwarz and convolution give
$ norm(v)_(r,1)<= (1-r^2/t^2)^(-1/2) norm(v)_t, quad
norm(u v)_r<=norm(u)_(r,1) norm(v)_r. $
The second inequality also holds with the two norms interchanged. Thus any solution in $H_r$ has the end summability needed in Section 2.

Write $b_u=S_l u$, $c_u=2P u+epsilon S_r u$. The quadratic part of $G$ is $N(W,W)$ for
$ N(u,v)=epsilon u y b_v - c_u y v -2 u y x v. $
On the interval $I=[a,beta_0]=[1.0145,1.01575]$,
$ norm(N(u,v))_r<=B norm(u)_(r,1) norm(v)_r, quad B=20.04, $
and likewise with the two norms interchanged. Indeed $2r+2r^2+2epsilon r^2/(r-1)<B$ there.

#lab[What the computation proves.] The data give two even series $W_*$ and $V$, represented by real matrices of orders 431 and 36. Put $A_U=G'(U)$ on nonempty even words, with output on odd words. Its domain is the graph domain of $Q^+$. All the other summands are bounded at the radii used here. We establish the following estimates.
#boxeq[
$ (W_*)_lambda=epsilon/2, quad norm(G(W_*))_(beta_0)<1.255 dot 10^(-8). $
At each of the two endpoints of $I$,
$ norm(A_(W_*)-A_V)<0.00302, quad A_V " is bijective", quad
 norm(A_V^(-1))<=12.234/0.110896. $
]
The last denominator is $0.152(0.71-0.012)+0.012 dot 0.4$. All terminating decimals in the estimates denote exact rationals. Sections 5–11 prove the inverse estimate. Sections 12–14 give the remaining bounds and the arithmetic checks.
#pagebreak()
= 4  /  Convergence to an exact solution

At each endpoint the Neumann series gives $norm(A_(W_*)^(-1))<=M=166$. The two inverses agree on the smaller space of data $H_(beta_0)$ by injectivity at $a$. The same bound holds throughout $I$ by interpolation of weighted $ell^2$ spaces. Explicitly, conjugate the common inverse by multiplication by $r^n$ on length $n$. For finite support test vectors apply the three-lines inequality to its matrix elements with $r=a^(1-z) beta_0^z$. The imaginary powers are unitary. Density gives the asserted operator. Its output belongs to the graph domain since $Q^+$ of that output equals the data minus bounded terms. Injectivity follows by embedding into $H_a$.

Let $r_j=a+(beta_0-a)2^(-j)$ and start from $W_0=W_*$. At radius $r_j$ solve
$ A_(W_j) u_j=-G(W_j), quad W_(j+1)=W_j+u_j. $
All corrections are even with zero empty coefficient. Set $C=28.55$ and
$ x_j=M B C 2^(j/2) norm(u_j)_(r_j), quad s_j=sum_(i=0)^j x_i. $
The cost of passing from $H_(r_j)$ to the summable norm at $r_(j+1)$ is at most $C 2^(j/2)$, since $C^2>beta_0^2/(a(beta_0-a))$. At the initial step
$ x_0<=M^2 B C norm(G(W_*))_(beta_0)<0.2. $
At $r_(j+1)$ the derivative has changed from $A_(W_*)$ by at most $2s_j/M$. As long as $2s_j<1$, the next inverse exists and has norm at most $M/(1-2s_j)$. The new residual is exactly $N(u_j,u_j)$, giving
$ x_(j+1)<=sqrt(2) x_j^2/(1-2s_j). $
Upper bounds on $x_0,dots,x_4$ are $0.2,0.095,0.032,0.0043,0.0001$. Thereafter the bounds halve at each step, keeping $s_j<1/3$ by induction.

It follows that the corrections converge absolutely in the summable norm at $a$, and $G(W_j)-->0$ in $H_a$. The bounded linear terms and the quadratic term converge there. Since $Q^+$ is closed, the limit belongs to its domain and solves the equation. This proves the theorem subject to the certificate estimates.

#refline[The two radii allow the Newton corrections to lose a little exponential decay at each step. No bounded multiplication claim for $H_r times H_r$ at a fixed radius is used.]

#pagebreak()
= 5  /  A criterion for the inverse

Work in ordinary $ell^2$ after conjugation by $r^n$ for either endpoint $r$. Let $D$ be the projection off $lambda$. Let $s=1$ on even words and $s=-1$ on odd words. In this section $V,b_V,c_V$ inside a concatenation operator already include their length weights. Put $S_l'=(I-L_x^* /r)^(-1)$ and $S_r'=(I-R_x^* /r)^(-1)$. Define
$ L &= -epsilon/r L_y^* S_l'+epsilon r L_(V y) S_l'-r L_(c_V y)-2 r^2 L_(V y x), \
 R &= 2/r R_y^*-2 r R_y+ epsilon/r R_y^* S_r'+epsilon r R_(y b_V) \
 &quad -2 r^2 R_(y x V)-r R_(y V)(2P_1+epsilon S_r'). $
Set $A_s=D(Q^+ +L+s R)D$ on its parity. Thus $A_1$ is precisely the derivative $A_V$ in the new coordinates. The odd operator is auxiliary. Since inputs are nonempty, we use $P_1$ in $R$ and keep that convention when extending $R$ to all words.

#lab[Two forms.] We construct a symmetric bounded operator $M$ interchanging parities on nonempty words, of norm at most $12.234$. With $mu=0.110896$ and $F={0,00,11,011,101}$, the certificate verifies for finite support real vectors of the corresponding parity
$ ⟨ M u,A_1 u ⟩ &>=mu norm(u)^2, \
 ⟨ M v,A_(-1) v ⟩ + sum_(w in F) abs((M v)_w)^2 &>= mu norm(v)^2. $
These extend to the graph domain by truncating in length. By symmetry of the forms the real-part estimates also hold for complex vectors. In particular $A_1$ is bounded below by $mu/12.234$.

#lab[Surjectivity.] Given odd $f$, solve $⟨ M z,A_1 u_N-f ⟩=0$ on the finite span of even nonempty words of length at most $N$, using this span for both $z$ and $u_N$. The first estimate gives invertibility of the square system and $norm(u_N)<=12.234 norm(f)/mu$. Pass to a weakly convergent subsequence with limit $u$. For fixed finite $z$, $M z$ has exponential decay (see Section 6), so $Q^+$ can be moved onto it. Thus $g=Q^+ u+D(L+R)u-f$ satisfies $M g=0$ coefficientwise. We have $sum_n norm(g_n)^2/(n+1)<infinity$.

Let $T_t$ multiply length $n$ by $exp(-t n)$. Section 6 gives $norm(T_t M T_t^(-1)-M)=O(t)$ for small positive $t$. Hence $norm(M T_t g)<=O(t) norm(T_t g)$. Moreover $t norm(A_(-1) T_t g)-->0$ by dominated convergence using the square-root bound on the charge. Apply the odd estimate to $T_t g$ and absorb the $O(t^2) norm(T_t g)^2$ term. This forces $norm(T_t g)-->0$, so $g=0$. Now $Q^+ u$ belongs to $ell^2$, as required.

#pagebreak()
= 6  /  Operators acting at the two ends

Use real matrix symbols $K_(a b)$ indexed by pairs of words. The left operator $T_l(K)$ substitutes $a$ for the prefix $b$, summed over all pairs with weights $K_(a b)$. In particular $T_l(f g^*)=L_f L_g^*$. For a right symbol we read every suffix from the right end inwards. In formulas below $bar(u)$ reverses a word. Define
$ K ⋄ H = sum_(a,b,u,v,w) K_(a b) H_(u v)
  |a w bar(u) ⟩ ⟨ b w bar(v)|. $
All five indices include the empty word. Write $K ∘ H$ for the part with $w=lambda$. If $E=lambda lambda^*$ then $T_l(K)=K ⋄ E$ and $T_r(H)=E ⋄ H$.

The symbols used here are finite sums of outer products of series with exponentially summable length norms. For fixed lengths of the four end words each rank-one summand has operator norm at most the product of its four Euclidean norms, by orthogonality across middle lengths. This proves absolute convergence in groups of fixed lengths. Conjugation by $T_t$ inserts the factor $exp(-t(abs(a)+abs(u)-abs(b)-abs(v)))$, proving the $O(t)$ estimate and the decay used above. The same grouping permits pairings with $g$ after exponential damping. A product $K ⋄ H$ of positive symbols is positive, since at each fixed middle word it is a sum of positive rank-one matrices.

#lab[The multipliers.] Denote the two symmetric symbols from the data by $Y,U$. $Y$ reverses parity and $U$ preserves it. Use
$ M=D(Y ⋄ U)D, quad Y_l=T_l(Y), quad U_r=T_r(U). $
For a word read from the right, let $J$ flip bit $i$ with weight
$ (-1)^(sum_(j<=i)x_j)(epsilon+2x_(i+1)), $
taking a missing bit to be zero. Here the signs refer to the input. Thus $J^*=-J$. Define symbols $q_l,q_r$ by
$ T_l(q_l)&="Sym"(Y_l(Q^+ +L))+4E, \
   T_r(q_r)&="Sym"(U_r(J+R)), quad "Sym"(T)=(T+T^*)/2. $
In the second line $J$ acts in reversed coordinates. These identities are first read as forms on finite words. The next sections produce the finite symbols explicitly. Uniqueness follows by subtracting the contribution with one common untouched bit.

#pagebreak()
= 7  /  Computing the one-sided symbols

Use a common list $f_i$ for each end, in the orientation of that end. Write $z=sum_(k>=0)r^(-k) x^k$. The 14 series consist of all words of length at most two and
$ z, quad z y, quad y z, quad z y z, quad y z y, quad z y y, quad y y z. $
The data give the matrices in $Y=sum y_(i j) f_i f_j^*$ and $U=sum u_(i j) f_i f_j^*$ in the order of #raw("mult_basis"). Each $f_i$ has parity $sigma_i=±1$. Let $P_0$ retain nonempty words ending in $x$, and $X_e$ flip the final bit, killing $lambda$.

First calculate the charge parts. For each $y_(i j)$ include its multiple of
$ (Q^+ f_i) f_j^* -2sigma_i sum_((d,h) in {(x,y),(y,x)}) ((P_0 f_i)d)(f_j h)^*. $
Indeed, on $f_i w$, the untouched part $w$ sees virtual bit one except when the prefix ends in zero. Its internal $Q^+$ contribution cancels on symmetrization because $y_(i j)$ pairs opposite parities. For $u_(i j)$ use
$ -(J f_i) f_j^* -2sigma_i ((X_e f_i)y)(f_j y)^*. $
Here $J$ is skew and the next bit can change the charge on the last symbol of $f_i$. The internal $J$ terms cancel because $U$ pairs equal parities. Symmetrize both formulas. Add $4(E-x x^*-y y^*)$ to the left symbol. This telescopes to $4E$ as an operator.

For the remaining terms express the operator $L$ or $R$ of Section 5 in its own orientation as $sum_h L_(F_h) L_(g_h)^*$, with $g_h$ among $lambda,z y,z,y$. For example the three left outputs, in that order, are
$ -r c_V y-2r^2 V y x, quad -(epsilon/r)lambda, quad epsilon r V y. $
Use the prefix correlation $[f,g](w)=sum_v f(v) g(v w)$ and put $d=[f_i,F_h]$, $c_0=d(lambda)$. Applying the adjoint substitution on the output of $f_i f_j^*$ gives the symbol
$ (g_h [F_h,f_i]) f_j^* + g_h (f_j (d-c_0 lambda))^*. $
This partitions the matched prefixes according to which is longer, counting equality only once. Sum with the respective coefficients and symmetrize. The right outputs are read from #raw("joint") in #raw("symbols.py"), or equivalently obtained by reversing the suffixes of $R$. In particular $P_1=R_y R_y^*$ in the original orientation.

#pagebreak()
= 8  /  When the two ends meet

For a parity-$s$ input $v$ put $K=q_l+beta Y$, $H=U+s q_r/beta$, $beta=0.365$. The form of $K ⋄ H$ on that parity retains exactly $q_l ⋄ U+s Y ⋄ q_r$. In $⟨M v,A_s v⟩$ there are four corrections to this expression. The following description uses unprojected symbols unless the projection is stated explicitly.

#lab[1  /  The added empty-word term.] Subtract $4 E ∘ U$. This is what remains of the telescoping term of Section 7 when the middle word is empty.

#lab[2  /  Adjacent ends.] Acting on $a w bar(u)$, the charge flips a bit in one of the three factors. For the middle word use virtual bit one. Its internal charge cancels under interchange of the two prefixes because $Y$ is odd. The correction at its first bit is exactly the $P_0$ term of Section 7. On the reversed suffix the charge acts as $-s J$, since the word before the flip has parity $-s$. A nonempty $w$ gives exactly the right boundary correction of Section 7. For $w=lambda$, the preceding bit is one when $a$ is empty or ends in one. The extra term, before symmetrizing, is
$ -2s ((I-P_0) Y) ∘ (X_e Pi U), $
where $Pi$ multiplies a word by its parity. Every product inside parentheses here is ordinary multiplication of word matrices.

#lab[3  /  Substitutions across both ends.] In applying $L^*$ to $Y ⋄ U$, Section 7 already includes all stripped prefixes stopping inside $a$ or $w$, including their endpoints. If stripping continues over a nonempty word $t$ into the suffix, add the terms
$ sum_(h,a,b,w,t,u,v') Y_(a b) U_(u bar(t),v') F_h(a w t)
  |g_h bar(u)⟩⟨b w bar(v')|, quad t != lambda. $
The right correction has the same formula with ends exchanged, all physical words reversed and a factor $s$. We give finite matrices for these sums in Section 10.

#lab[4  /  Projection.] Only odd inputs can produce an empty output. For these subtract the product of the two empty coefficients. The first is that of $(Y ⋄ U)v$. The second is the pairing of $v$ with
$ -(epsilon/r)(z y + y z) -(2/r)y. $
For odd $v$ add the five squares of Section 5 after this subtraction. Each matrix term above is used as a quadratic form, so only its symmetric part matters.

#pagebreak()
= 9  /  Positive forms and the boundary calculation

Define $S$ on symbols by appending one common bit to both indices, summed over the two bits. This uses the end's own orientation. Write
$ K'=K-gamma E, quad H'=H-delta E, quad gamma=0.152, quad delta=0.012. $
The data supply positive symbols $D_l,D_r$ with
$ B_l=K'-D_l+S D_l>=0, quad B_r=H'-D_r+S D_r>=0. $
For odd input the right inequality is conjugated by $Pi$ on *both* $H'$ and $D_r$. This changes the sign of $q_r$ and leaves $U$ fixed. The one-bit shifts respect the conjugation.

As $(D_l-S D_l) ⋄ H'=D_l ∘ H'$, expansion yields
$ K' ⋄ H' = B_l ⋄ B_r + K' ∘ D_r+D_l ∘ (H'-D_r)+(S D_l) ∘ D_r. $
The first term is positive. The certificate checks that the other three terms together with the four corrections and, for odd input, the five squares, are nonnegative. After restoring the shifts by $gamma,delta$ the remaining form on parity $s$ is
$ gamma T_r(U)+delta T_l(q_l)-gamma delta I. $
The odd terms disappear on a single parity. Further one-sided certificates give
$ T_l(q_l)>=0.4 I, quad 0.71 I<=U_r<=1.44 I, quad norm(Y_l)<=8.1. $
Indeed $T_l(S D_l)=T_l(D_l)$, so the same storage inequality certifies each one-sided lower bound, and similarly at the right. The lower bound on $Y_l$ gives its upper bound by parity. This proves the two forms of Section 5 with constant $mu$.

#lab[Finite test for a symbol.] Use columns $v_w$ for left words with $v_lambda=b_l$, $v_(w i)=A_i v_w$ and a row $e_l^*$ extracting the empty coefficient, so $e_l^* v_w=1_(w=lambda)$. A matrix $P$ represents the symbol $v_a^* P v_b$. With $G=[b_l,A_0,A_1]$, the tests for the first inequality are
$ D_l>0, quad G^*(K'-D_l)G+"diag"(0,D_l,D_l)>0. $
This follows by splitting a test vector into its empty value and its two final-bit sections. Use $u_w,b_r,B_i,e_r$ on the right. The representation may be changed by any invertible parity-preserving change of coordinates.

#pagebreak()
= 10  /  Finite matrices for the boundary

For finite support $h$ of parity $s$ on nonempty words, form
$ X=sum_(a,u) h_(a bar(u)) v_a u_u^*, quad Z_i=sum_(a,u) h_(a i bar(u)) v_a u_u^*. $
Thus $⟨h,(P ∘ D)h⟩=⟨X,P X D^*⟩_F$, with the Frobenius pairing. The last term of Section 9 contributes $sum_i ⟨Z_i,D_l Z_i D_r⟩_F$. We have
$ e_l^* X e_r=0, quad (I-b_l e_l^*) X=sum_i A_i Z_i, quad
 X(I-e_r b_r^*)=sum_i Z_i B_i^*. $
The second identity groups the nonempty prefixes by last bit, and the third groups the nonempty suffixes by first physical bit. Their squared errors and the square of the first scalar, multiplied by 850, can therefore be added. Keep only entries of parity $s$ in $X,Z_0$ and $-s$ in $Z_1$. This gives the order 10,836 form in #raw("contact.py").

#lab[Crossing a suffix.] For the left substitutions of Section 7 write $F_h(w)=a M_w d_h$ in a common representation with $M_w=M_(w_1) dots M_(w_n)$. Let $Theta=sum_h g_h d_h^*$ where each $g_h$ is its coefficient column in the left basis. Include among the coordinates the column $Z v_w$ defined by
$ (Z v_w)^* = sum_(w=b t) sum_p Y_(p b) a M_(p t). $
The contribution of part 3 in Section 8 is the Frobenius pairing of $X$ with
$ Theta sum_(t != lambda) M_t^* Z X U B_t, quad B_t=B_(t_1) dots B_(t_n). $
Indeed $u_(u bar(t))=B_t u_u$. Expanding the sums now gives that term exactly. The right formula uses $X^*$, the opposite end matrices, and the sign $s$. The sum is geometric in the map $W mapsto sum_i M_i^* W B_i$. Only the 14 right multiplier coordinates are needed, as they are closed under removal of the last bit.

#lab[The five squares.] Expand the image of each indicated word under $Y ⋄ U$ over all splits. To express a term using $X,Z_0,Z_1$, if the middle has length at least two absorb its first bit into the prefix. If two bits still remain, absorb its last bit (one for these words) into the suffix. The resulting vectors are present in the finite bases. The vacancy pairing and all five squares are thus ordinary products of linear forms.

#pagebreak()
= 11  /  Coordinates and the multiplier norm

#lab[Constructing the coordinates.] The core series are monomials separated by $y$'s. Between separators store $x^k$ by the integer $k$ and $z^k$ by $-k$. Use $x z=z x=r(z-lambda)$ for products. For the final-bit section of $z^k$ at $x$ use $(z+ dots +z^k)/r$. At a $y$ one may omit any final $z^k$ and remove that $y$. The initial-bit sections are obtained by reversal. Closing under final-bit sections gives the transition matrices for the core.

For $Q$ use the product rule of Section 2, multiplying the last two terms by the parity of the left factor if it is odd. For $J$, on two factors $f g$ with $f$ of parity $sigma$, the rule is
$ J(f g)=(J f)g+sigma f(J g)+2sigma(X_e f) P_("first " y) g. $
Here $Q z=J z=epsilon z y z/r$ and $Q^+=Q+2X$. These rules build the charge symbols in #raw("series.py"). For the correlations in Section 7, sum the prefix matrices $M_t$ against the initial-bit sections of a monomial. A leading geometric factor yields a self term $M_x/r$ in this recursion, eliminated with $(I-M_x/r)^(-1)$. The same computation gives the columns for $Z$ by the recurrence of Section 10, splitting off the last bit of $t$ or taking $t=lambda$. All series have exponential decay in the working coordinates. This follows from the stability test below for $V$, the geometric rate $1/r$, and closure under finite products and the displayed correlations.

#lab[Bounding $M$.] In this paragraph restrict the two lists to the 14 multiplier coordinates. Let $J_0 h=X$ include the empty word. Set $T(W)=sum_i A_i W B_i$ and $S=(I-T)^(-1)-I$. In $Y_l U_r$ the excess over $Y ⋄ U$ is exactly $J_0^* O J_0$ with $O(W)=Y S(W U)$, by letting the prefix consume a nonempty piece of the replaced suffix. Put $C=sum_a v_a v_a^*$, $D=sum_u u_u u_u^*$. Pairing two splits of the same word gives
$ J_0 J_0^*(W)=C W D + R(W)+R^*(W), quad R(W)=S(C W)D. $
Equal splits give the first term. The two strict orders give the others. With $P=J_0 J_0^*+10^(-6)I$, the checker verifies $P>0$ and $P O^* P O P<0.57^2 P$. Thus $norm(P^(1/2) O P^(1/2))<0.57$. Since $P^(-1/2)J_0$ is a contraction, $norm(M)<=8.1 dot 1.44+0.57=12.234$.
#pagebreak()
= 12  /  From 36 to 431 states

The data use rows $a$, two transition matrices $T_x,T_y$ and columns $b$ for the coefficients $a T_w b$. In $W_*$ rescale $a$ by $epsilon/(2a b)$ exactly. Parity is verified from the block patterns. The series $f=W_*-V$ uses the direct sum, with a minus on one row. Set $t=1.023$. The following estimates use Gramians
$ H_s=sum_w s^(2 abs(w)) T_w b b^* T_w^*, quad
  K_s=sum_w s^(2 abs(w)) T_w^* a^* a T_w $
for this difference, with $s=r,t$. For example $norm(f)_t^2=a H_t a^*$. To measure $S_l f$ use $a(I-T_x)^(-1)$ as the row, and for $S_r f$ use $(I-T_x)^(-1)b$ as the column. Let the three resulting norms be $F,B_0,D_0$.

#lab[Concatenation norms.] For $hat(f)(w)=r^(abs(w)) f(w)$, put $g=K_r b$ and $c=norm(f)_r^2$. In $L_(hat(f))^* L_(hat(f))$ the diagonal is $c I$. The rest consists of prepending each nonempty $w$ with coefficient $r^(abs(w))g^* T_w b$, plus the transpose. Indeed the two contributing prefixes must be comparable. Grouping by length and using Cauchy–Schwarz gives
$ norm(L_(hat(f)))^2 <= c + 2 sqrt((J^2-1)(g^* H_t g-c^2)), quad J=t/sqrt(t^2-r^2). $
For appending reverse every word, interchanging $a^*$ and $b$, the two Gramians and the directions of the transitions. Denote the two bounds on the norms by $l_0,r_0$.

Use Section 5 on the difference. Each occurrence of the weighted $f$ as a concatenation costs at most the respective norm bound. For the weighted $b_f$ and $c_f$ use the summable norms, bounded by $J B_0$ and $J(2F+epsilon D_0)$. This proves
$ norm(A_(W_*)-A_V) <= (l_0+r_0)(epsilon r^2/(r-1)+2r^2)+2r r_0
  + J r (2F+epsilon(B_0+D_0)). $
The two evaluations are below $0.002834$ and $0.003010$. The small series $V$ need not satisfy the nonlinear equation or the prescribed empty coefficient. It is used only to estimate a derivative.

#refline[The two inverses in the Gramian calculation and the geometric factor in the substitution calculation are justified by the stability test in Section 13.]

#pagebreak()
= 13  /  The residual and its rigorous evaluation

For $W_*$ put $p=a(I-T_x)^(-1)$ and $q=(I-T_x)^(-1)b$. In five blocks of sizes $431,431,431,2,431$ the row and column for $G(W_*)$ are
$ l=(a,(epsilon+2)a,a,(a b,0),-epsilon p T_y), $
$ h^*=(0,0,(T_y(2 b+epsilon q))^*,(0,-2),b^*). $
For bit $i=0,1$ use $d=(-1)^i$, $T_0=T_x,T_1=T_y$ and the transition
$ M_i=mat(d T_i,d(epsilon+2 i)T_i,0,0,0;
  0,0,0,0,T_(1-i);
  0,0,T_i,F_i,H_i;
  0,0,0,0,J_i;
  0,0,0,0,T_i). $
Here $F_0=H_0=0$, $F_1=[T_y b,b]$, $H_1=epsilon(b p-q a)$, $J_0$ has rows $0,-2a$, and $J_1$ has rows $-2a,0$. The first two blocks mark a flipped bit and its predecessor. The third produces $R_y^* c$ and starts the concatenations, and the fourth accounts for $-2W y$, the last-bit projection in $c$, and $-2W y x W$. The fifth also produces $-epsilon L_y^* b_W$ from its initial row. Expanding paths gives exactly Section 2.

#lab[Stability.] For $Phi(X)=t^2 sum_i T_i X T_i^*$ on the direct sum of Section 12, the checker supplies $R=L L^*$ with $R-Phi(R)>=I/2$, by bounding the row sums of the error from $I$. Thus $R>0$, $Phi(R)<=(1-1/(2 norm(R)))R$ and $sum_k Phi^k(I)<=2R$. The same test is performed on transposed transitions. This gives exponential decay on both components and on all smaller radii. Upper triangular extensions with these diagonal transitions, signs or zero blocks retain exponential decay, by convolution of the finitely many diagonal stretches in any block path.

#lab[Errors.] For a Gramian an entrywise defect at most $u$ in order $m$ yields an entrywise error at most $2 m u "tr"(R)$ by summing the positive map. For the five-block system at $s=beta_0$ the checker instead verifies a symmetric supersolution
$ X-s^2 sum_i M_i X M_i^* >= h h^*. $
It adds $10^(-24) I$ to the right-hand side and bounds the Frobenius norm of the error by a sum of block bounds smaller than this addition. Iteration gives $norm(G(W_*))_s^2<=l X l^*$.

#pagebreak()
= 14  /  Verifying the inequalities

The witness is #raw("data.npz"). The checker treats its finite binary64 inputs as dyadic numbers. It uses Arb balls at 192 bits for algebraic identities involving inverses, Gramians, coefficient conversion and the small matrix tests. Floating-point solvers supply candidates. The tests use the errors in their defining equations. For a small symmetric matrix $A$ the checker verifies that a square congruence $L^* A L$ has strictly positive diagonal larger than the sums of absolute off-diagonal entries. This also proves $L$ invertible.

#lab[The four large forms.] Each is an explicit sum of restricted Kronecker products and outer products on the three blocks of Section 10. The checker subtracts $8 dot 10^(-5) I$, forms the lower triangle in binary64, and obtains a proposed lower triangular Cholesky factor $L$. Two independent error budgets suffice.

+ *Assembly.* Each factor is converted to a binary64 array $X$ with absolute entrywise errors below $2^(-48) abs(X)+10^(-26)$ and entries below $10^7$ in magnitude. There are fewer than 800 summands. For the Frobenius norm of the assembly error use
  $ 10^(-9)+10^(-12) sum_"terms" norm(X)_F norm(Y)_F. $
  Indeed the norm of each unrestricted product is the product of the two norms. With unit roundoff $u=2^(-53)$, one multiplication and at most 801 additions give a factor below $10^(-13)$ on the sum of absolute products. The relative conversion errors, reflection of the lower triangle and rounding of the norm estimate fit in the displayed coefficient. Even with 60,000 rows the two absolute conversion floors cost less than $10^(-9)$ in total.
+ *Factor.* For the rounded symmetric matrix $C$ the separate C routine computes the lower triangle of $C-L L^*$ with fused multiply-adds. Write $d_i$ for the computed absolute row sums after reflection and $w_i$ for the computed row sums of $abs(L) abs(L)^*$, using entrywise absolute values. At order $n<=60000$ an upper bound on the operator norm of the exact difference is
  $ max_i (2d_i+4 n u w_i+10^(-90)). $
  Each dot product uses at most $n$ roundings, with error factor $n u/(1-n u)$ on the absolute products. The extra factors cover subtraction and the nonnegative sums. The additive allowance covers underflow given the dimension and magnitude checks.

The program requires twice the sum of the budgets below the subtracted shift. The result is positive definiteness of the unshifted form. The arithmetic assumes ordinary binary64 round-to-nearest and no reassociation of sums. The reproduction instructions list the compiler flags and dependencies.
