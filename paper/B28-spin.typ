#set document(date: none, title: "A single-spin test for zero energy density in the supersymmetric Kitaev chain", author: "Brett Kuprel", keywords: ("B28", "Supersymmetry", "Kitaev chain"))
#let ink = rgb("#142f45")
#let sea = rgb("#006a63")
#let gray = rgb("#455f72")
#let pale = rgb("#edf6f4")
#let rule = rgb("#b5cfcd")
#let gold = rgb("#955312")
#let sans(x) = text(font: "Lato", x)
#let tag(x) = text(font: "Lato", fill: sea, weight: "bold", size: 9.2pt, tracking: 0.6pt, x)
#let small(x) = text(font: "Lato", size: 9.6pt, fill: gray, x)
#let lead(x) = text(font: "Lato", size: 11pt, fill: sea, weight: "bold", x)
#let key(body) = block(width: 100%, fill: pale, inset: (x: 12pt, y: 10pt), stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)
#let ruleline() = line(length: 100%, stroke: 0.6pt + rule)
#let note(body) = block(width: 100%, above: 10pt, inset: (top: 7pt), stroke: (top: 0.5pt + rule), small(body))
#let sub(t) = block(above: 13pt, below: 8pt, text(font: "Lato", weight: "bold", size: 12pt, fill: sea, t))
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 22mm),
  header: context [
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr) #small[Research note  ·  31 December 2026]
    #v(2pt)
    #ruleline()
  ],
  footer: context [
    #ruleline()
    #v(2pt)
    #small[Brett Kuprel #h(6pt) / #h(6pt) A single-spin test for zero energy density]
    #h(1fr)#text(font:"Lato", weight:"bold", fill:sea, size:9.5pt)[#counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 12.55pt, fill: ink, lang: "en")
#set par(leading: 0.74em, spacing: 0.87em, justify: true)
#show heading: it => block(above: 0pt, below: 13pt, text(font: "Lato", size: 18pt, fill: ink, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#show link: set text(fill:sea)
#show raw: set text(size:9.6pt)
#let divisions(cols,..items) = align(center,table(columns: cols, align:left+horizon, stroke:none,
  fill:(x,y)=> if y==0 {rgb("#dcefeb")} else if calc.even(y) {rgb("#f2f6f8")},
  inset:(x:7pt,y:5pt),..items))
#let lab(x)=text(size:9.5pt,font:"Lato",weight:"bold",x)

#block(above:0pt,below:15pt,text(font:"Lato",weight:"bold",size:22.6pt,fill:ink,hyphenate:false)[A single-spin test for zero energy density\ in the supersymmetric Kitaev chain])
#sans[*Brett Kuprel*] #h(1fr) #small[Stanford University]
#v(1pt)
#small[Companion to the 24 December 2026 preprint #h(1fr) #link("https://openquantumproblems.com/p/B28")[Problem B28]]
#v(6pt)
#lead[Abstract.] The energy density of the periodic interacting Kitaev chain can be read from one spin of a related open chain. We prove a dichotomy for the overlap of its positive ground vector with the vector obtained by flipping that spin. At zero density the squared overlaps are summable over chain lengths. At positive density they have harmonic order. The proof controls ratios of adjacent amplitudes uniformly in the length. We also obtain a finite test from the response to adding a spin.

#key[
  #lead[Theorem 1.] Fix $0<alpha<1/2$ and a distance $i>=0$ from the left end. Let $u$ be the positive unit ground vector of the one-pin square on $n+1$ bits defined in §1. Define $A_(n,i)=⟨u,X_i u⟩$. Then
  $ e(alpha)=0 quad <==> quad sum_(n=0)^infinity A_(n,i)^2 < infinity. $
  If $e(alpha)>0$, then $c <= (n+2) A_(n,i)^2 <= C$ eventually for some $0<c<=C<infinity$. The constants can depend on $alpha$ and $i$.
]

#sub[Why measure a single spin?]
To rule out a second transition it would suffice to compare just the first spin at pairs of nearby parameters. Even a finite multiplicative loss is allowed, provided it stays bounded as the lengths increase. Section 11 gives precise conditions. Proving such a comparison remains open.

#sub[What the test measures]
For the probability law $pi(x)=u(x)^2$, the overlap is $sum_x sqrt(pi(x) pi(x^i))$, where $x^i$ flips bit $i$. This is the Hellinger affinity of two distributions on the entire chain. Computing it still requires the full ground vector.

#sub[The first term]
Set $t=1/alpha-2$. For $n=0$ the two-by-two charge in §1 is $(1+t)Z+t X-I$. The ground vector of its square points along the positive field, giving
$ A_(0,0)=t/sqrt((1+t)^2+t^2). $
At $alpha=8/17$ this equals $1/sqrt(82)$. The criterion concerns the entire sequence of such measurements.

#note[*Formal verification.* Section 14 links the Lean proofs of the tests, the uniform ratio bound and the comparison theorems.]
#pagebreak()
= 1   From the periodic charge to a cut

Let $X_i,Z_i$ denote Pauli matrices, $P_i=product_(j<i) Z_j$ and $P_0=I$. On $N>=3$ sites the periodic charge and Hamiltonian of [1, 2] in the convention of [3] are
$ Q_N &=(1-alpha)sum_(i=0)^(N-1)P_i X_i+alpha sum_(i=1)^(N-1)P_(i-1)X_i+alpha X_0 Z_(N-1), \
  H_N &=1/2 Q_N^2, quad E_N=min "spec" H_N, quad e(alpha)=lim_(N -> infinity) E_N/N. $
We use the existence and continuity of the density established in [3]. Throughout the note write
$ t=1/alpha-2>0, quad g=1+t, quad d=2(2+t)^2 e(alpha). $

#sub[The one-pin charge]
On $m$ free bits numbered from zero, set $X_j=I$ for $j>=m$ and $Z_(-1)=I$. Hence $P_m$ is parity. Put $T_m=X_0$ and $G_j=X_j X_(j+1)$. With $gamma_j=P_j X_j$, define
#key[
$ C_m=sum_(j=0)^m (g I-Z_(j-1))gamma_j, quad F_m=min "spec" C_m^2. $
]
Here $C_0=t I$. We work over the reals. Multiplication of the Pauli strings gives
$ C_m^2=(t^2+m(g^2+1))I-2 sum_(j=0)^(m-1) (g Z_j+(g I-Z_(j-1))G_j). $
Indeed distinct summands of $C_m$ anticommute except at successive indices, whose anticommutator contributes the term with $G_j$.

#sub[The sign on the ground line]
The off-diagonal entries of the square are nonpositive. The flips $G_j$, $0<=j<m$, generate all bit flips and occur with coefficients of magnitude at least $2t$. Perron–Frobenius gives a unique positive unit ground vector $u_m$. Since $C_m$ preserves this line, write $C_m u_m=s_m u_m$. The row at the empty configuration gives
$ s_m=t (1+sum_(j<m) frac(u_m(e_j),u_m(0)))>=t, quad F_m=s_m^2, $
where $e_j$ is the word with a single one at position $j$.
#note[In Theorem 1 we take $m=n+1$ and $u=u_(n+1)$. This leaves one more site in the original chain, which accounts for the factor $n+2$.]
#pagebreak()
= 2   Relating cut energies to the ring

Conjugate $Q_N$ first by all the $X_i$, then by the product of $Z_i$ on odd sites. Divide by $alpha$. The coefficient of the flip at $j$ is now $(g I-Z_(j-1))P_j$, with the predecessor interpreted periodically. Remove the closing term $-Z_(N-1)X_0$. Denote the resulting open charge by $R_N$ and the least eigenvalue of its square by $U_N$. These open operators also make sense for $N=1,2$.

The two scaled charges differ by an operator of norm one. Their least singular values therefore differ by at most one. Since $(2E_N)/(alpha^2 N) -> d$, we get $U_N/N -> d$.

#sub[One extra site]
Take $N=m+1$. The open charge commutes with $X_m$. Its restriction to $X_m=+1$ is $C_m+T_m$. Parity anticommutes with $R_N$ and exchanges the two sectors. Both restrictions have the same squared minimum. For $m>=1$ the anticommutator
$ C_m T_m+T_m C_m=2(t I-G_0) $
gives $(C_m+T_m)^2=C_m^2+(2t+1)I-2G_0$. Since $G_0$ is a permutation of norm one, testing against $u_m$ on the right and using the operator lower bound on the left yields
$ F_m+2t-1 <= U_(m+1) <= F_m+2t+1. $

#sub[A bound at each length]
Join two open blocks. In each block take a ground density matrix of the square that is parity invariant and has zero expectation of the last $Z$. Such a matrix is obtained by averaging a ground vector in the last $X=+1$ sector with its parity image. Use the product of these density matrices.

For clarity, the square has the expansion
$ R_N^2 &=(N g^2+N-1) I-2g sum_(i=0)^(N-2) (Z_i+G_i) \
   &quad +2 sum_(i=1)^(N-2) Z_(i-1)G_i. $
An empty sum vanishes. On joining the blocks, the constant increases by one. Each other new term contains either an odd flip in each block or the last $Z$ of the left block times an operator of the right block. Each has zero expectation. Hence $U_(k+l)<= U_k+U_l+1$. Repeating a block and taking the limit gives $N d <= U_N+1$.
#key[
  #lead[Lemma 2.] The one-pin minima obey
  $ lim_(m -> infinity) F_m/(m+1)=d, quad (m+1)d <= F_m+2g. $
]
#note[At $m=0$ the same conventions give $G_0=T_0=I$ and $C_0+T_0=g I$. In this case $U_1=F_0+2t+1$ follows directly.]
#pagebreak()
= 3   A strict threshold for zero density

#key[
  #lead[Lemma 3.] For every $t>0$,
  $ d=0 quad <==> quad F_m<1/2 quad "for every" m>=0. $
]
Boundedness implies zero density by Lemma 2. For the converse we connect two identical cuts through one more bit.

#sub[Two pinned ends]
Write $D_m=C_m-P_m$ and let $b_m$ be its eigenvalue on the positive unit ground vector of $D_m^2$. Subtracting $P_m$ changes only diagonal entries of the square, since $P_m$ anticommutes with every term in $C_m$ except the last. Section 12 proves the signed criterion $d=0 ==> b_m<0$ for every $m$.

The reflected one-pin charge $C'_m=D_m+T_m$ has the same squared minimum $F_m$ and signed value $s_m$ as $C_m$. Indeed the orthogonal transform of §12 exchanges $P_m$ and $T_m$ and fixes $D_m$. The off-diagonal graph of $(C'_m)^2$ stays connected. For $m>=1$ the added $T_m$ increases the magnitude of the first flip rate of $D_m^2$ by two, leaving the other rates unchanged. The signed ground value cannot pass through zero as $t$ varies, since its magnitude is $s_m>=t$. Its sign is positive for large $t$ by the vacuum row.

#sub[Joining through a middle bit]
On the two cuts and a middle bit, set
$ S=C_m ⊗ X ⊗ I+I ⊗ Z ⊗ C'_m, quad V=P_m ⊗ I ⊗ T_m. $
Permute the middle bit by the parity of the left block as in §7. In this basis $D_(2m+1)=S-V$. The two terms in $S$ anticommute. Hence $S^2>=2F_m I$ and a positive ground vector of $S^2$ with signed value $sqrt(2)s_m$ is obtained from the two one-pin ground vectors and the middle vector $(1+sqrt(2),1)$.

On the product of the two ground lines, the remaining matrix is $s_m(X+Z)$. Its eigenvalues are $plus.minus sqrt(2)s_m$. This identifies the positive sign at the separated endpoint even though the lowest eigenspace of the square has dimension two.

#sub[Why the inequality is strict]
Now vary $D_(2m+1)+r V$ from $r=0$ to $1$. Since $V^2=I$, the off-diagonal entries of its square interpolate linearly. They stay nonpositive, with connected graph for $r<1$. At $r=1$ every limiting nonnegative unit ground eigenvector of the charge has positive overlap with the displayed vector. Its signed value must therefore be positive. If $d=0$, the sign at $r=0$ is negative. There is a unit kernel vector $v$ at some $0<r<1$. Thus
$ 2F_m <= norm(S v)^2=(1-r)^2 norm(V v)^2 <1. $
This proves the strict inequality, including the exclusion of equality.
#pagebreak()
= 4   The first spin and the first bond

On a tail with $n$ bits write $C=C_n$, $T=T_n$. Insert a bit at the left and vary its coefficient $r>=0$. The new charge and its ground energy are
$ L(r)=mat(C,r I; r I,-C-2T), quad W(r)=min "spec" L(r)^2. $
In particular $L(t)=C_(n+1)$. At $r=0$ the ground vector is $(u_n,0)$ and $W(0)=F_n$. For $n>=1$, the lower block of the square exceeds $C^2$ by $4(g I-G_0)>=4t I$ using §2. For $n=0$ this difference is $4g I$.

#sub[Monotonicity at the first site]
For $r>0$ the off-diagonal blocks of $L(r)^2$ equal $-2r T$. The positive unit ground vector $v_r$ exists by connectedness. Write $L(r)v_r=s(r)v_r$ and extend to $r=0$ by the vector above. For $0<=a<b$, symmetry gives
$ (s(b)-s(a))⟨v_a,v_b⟩=(b-a)⟨v_a,X_0 v_b⟩>0. $
In particular $s(r)>=s_n>0$ and $W(r)=s(r)^2$ increases.

#sub[An estimate that telescopes]
Write $B_n(t,r)=⟨v_r,G_0 v_r⟩$ in the enlarged chain and define the first-bond deficit $D_n^*=t-B_n(t,t)$. The anticommutator of $L(r)$ with $X_0$ equals $2(r I-G_0)$. Taking its expectation gives
$ 0<=r-B_n(t,r)=s(r)⟨v_r,X_0 v_r⟩<=r. $
Test $L(a)^2$ on $v_t$ with $a=t-D_n^*$. Expanding the squared norm and using the identity above gives
$ F_n=W(0)<=W(a)<=W(t)-2(D_n^*)^2+(D_n^*)^2. $
#key[
  #lead[Lemma 4.] With $A_(n,i)=⟨u_(n+1),X_i u_(n+1)⟩$ one has
  $ D_n^*=s_(n+1) A_(n,0), quad (D_n^*)^2<= F_(n+1)-F_n. $
  At zero density, Lemma 3 yields $sum_n (D_n^*)^2 <= 1/2-t^2$.
]
#sub[A first consequence]
Since $s_(n+1)>=t$, the theorem at $i=0$ in the zero-density case is now immediate. In particular, already at finite $m$ we have
$ d=0 quad ==> quad sum_(n=0)^(m-1) t^2 A_(n,0)^2 < 1/2-t^2. $
The converse requires a lower bound on the deficit at positive density. The next three sections obtain one by comparing the same vector at neighboring configurations.

#note[The star distinguishes the scalar deficit from the two-pin matrix $D_n$.]
#pagebreak()
= 5   Uniform control of adjacent flips

We prove a ratio bound which holds at every configuration of every cut. In this section fix $m$, abbreviate $u=u_m$, $s=s_m$ and set $H=s^2 I-C_m^2$. Thus $H u=0$. All matrix inequalities in §§5–6 refer to individual entries.

#key[
  #lead[Theorem 5.] For each $t>0$ there is $R=R(t)>=1$ independent of $m$ and $i$ such that
  $ R^(-1) u <= G_i u <= R u. $
]
A single term in the eigenvector equation would give a bound growing with $m$, since the diagonal contains the energy of the whole cut. Instead we compare the equation with its conjugate by a flip. All distant terms cancel.

The following two local facts about $H$ suffice. First, if $x!=y$ then $H_(x y)>=2t(G_j)_(x y)$ for every $j$. Second,
$ G_i H G_i <= H + 4 (G_(i+1)+G_(i+2)) + delta I, quad delta=8g. $
Indeed conjugation by $X_i$ changes the sign of $Z_i$. In the expansion of §1 this affects only one field and the coefficient of the next flip. The two single flips together give the displayed bound, also at the right end.

#sub[Combining positive trial vectors]
Let $E,F$ have nonnegative entries and satisfy $H_(x y)>=t(E+F)_(x y)$ off the diagonal. Put $beta(c)=2c+c^2/t$ for $c>=0$. For positive vectors $v,z$ suppose
$ (H+beta(c)E)v <= a v, quad (H+beta(c) F)z <= b z. $
Then $w=sqrt(v z)$, formed entrywise, satisfies
$ (H+c(E+F))w <= (a+b)/2 w. $

To see this, put $h=H_(x y)$, $l=E_(x y)$ and $r=F_(x y)$ for $x!=y$. The bound $h>=t(l+r)$ gives
$ (h+c(l+r))^2 <= (h+beta(c)l)(h+beta(c)r). $
Multiply by $(v_y z_y)/(v_x z_x)$, take square roots and apply the arithmetic–geometric mean inequality. The diagonal terms are bounded by their arithmetic mean since $beta(c)>=2c$. Summing in $y$ proves the assertion.

#note[This argument uses a geometric mean of vectors. It leaves the diagonal of $H$ unrestricted and accommodates $G_j=I$ beyond the last bit.]
#pagebreak()
= 6   Proof of the ratio bound

Here are explicit constants. Their size is immaterial to the qualitative test.
$ B=beta(beta(beta(4))), quad rho=2(B+delta), quad mu=rho/4+delta, \
  K=2+mu/(2t), quad R=K^2. $
We construct positive vectors $v_i$ from right to left with
#key[
$ u<=v_i<=K^4 u, quad (H+B G_i)v_i<= rho v_i. $
]
For $i>=m$ take $v_i=u$. Assume the two later vectors are available. Apply the geometric-mean assertion of §5 to $v_(i+1),v_(i+2)$. Take the geometric mean with $u$ twice more, using zero for the second added matrix at each step. The resulting vector
$ w=u^(3/4)(v_(i+1)v_(i+2))^(1/8) $
satisfies $u<= w<=K u$ and
$ (H+4(G_(i+1)+G_(i+2)))w <= rho/4 w. $
At the first step the added matrix is $beta(beta(4))(G_(i+1)+G_(i+2))$ with scalar bound $rho$. The next step uses $beta(4)$ and $rho/2$. The off-diagonal hypothesis of §5 holds at each step. In particular $H w<=mu w$. With $F=G_i$, the conjugation estimate also gives $H(F w)<=mu F w$.

#sub[Contact at the largest ratio]
Take $q=max_x frac(u_x,(F w)_x)$. At a maximizing coordinate $x$ the vectors $u$ and $q F w$ agree. All other entries of $u$ are bounded above by the corresponding entries of $q F w$. Since $H-2t F$ has nonnegative off-diagonal entries, comparison at $x$ gives
$ -2t(F u)_x <= q mu (F w)_x-2t q w_x. $
Using $F u<=F w$ and $w_x>=u_x=q(F w)_x$, we obtain $2t q^2<=q mu+2t$. In particular $q<=1+mu/(2t)$, so $F u<=q w<=R u$. Applying $F$ again gives the reverse inequality.

#sub[Closing the induction]
Set $v_i=w+F w$. This vector is fixed by $F$. We have $u<=v_i<=(K+K R)u<=K^4 u$ and
$ (H+B F)v_i <=(mu+B)v_i <=rho v_i. $
This completes the induction and proves Theorem 5 without any assumption on the energy gap above the ground line.
#pagebreak()
= 7   A finite bound on the density

For this section let $u=u_(n+1)$ and $s=s_(n+1)$. Since $X_(j+1)=X_j G_j$, Theorem 5 moves a single flip by one position at cost $R$ in either direction. All $X_j$ preserve entrywise inequalities. Iteration and Lemma 4 give
$ R^(-i) D_n^* <= s A_(n,i)<=R^i D_n^*. $

#key[
  #lead[Lemma 6.] For every $0<=m<=n$ we have
  $ F_m &<=1+2(t+2)(m+1) R^m D_n^*, \
  d &<= (3+2t)/(m+1)+2(t+2)R^m D_n^*. $
]
#sub[Cutting after the first block]
Write $k=n-m$. Group the bits as a front block of length $m$, one middle bit and a back block of length $k$. Replace the middle bit by its sum modulo two with the parity bit of the front block. Under this permutation each front $X_i$ gains a middle $X$ and the middle $Z$ gains $P_m$. The charge becomes $Y+W-V$, where
$ Y=C_m ⊗ X ⊗ I, quad W=I ⊗ Z ⊗ (C_k+T_k), quad V=P_m ⊗ I ⊗ T_k. $
For the back block, the leading term is $Z ⊗ g T_k$ before subtracting the coupling $V$ when $k>=1$. Its predecessor is the middle spin. The identity extends to the empty back block because $C_0+T_0=g I$.

The first two terms anticommute and $V^2=I$. Write $u$ also for the permuted vector. Pair the eigenvector equation with $Y u$ to get
$ s ⟨u,Y u⟩=norm(Y u)^2-⟨V u,Y u⟩>=1/2 (norm(Y u)^2-1). $
Since $Y^2>=F_m I$, this bounds $F_m$.

#sub[Returning to the original bits]
In the original basis $Y$ is precisely the sum of terms $j=0,dots,m$ of $C_(n+1)$. Each summand flips one bit, with coefficient of absolute value at most $t+2$. Positivity of $u$ gives
$ s ⟨u,Y u⟩ <=(t+2)sum_(j=0)^m s A_(n,j) <=(t+2)(m+1)R^m D_n^*. $
This proves the first bound. Apply Lemma 2 and divide by $m+1$ for the second.
#note[The same permutation proves the joining identity of §3. Subtracting the right pin subtracts $I ⊗ Z ⊗ P_k$ in this basis.]
#pagebreak()
= 8   The two possible rates

#sub[Zero density]
When $d=0$, the upper comparison in §7 and $s_(n+1)>=t$ give, for any choice of positions $i_n$,
#key[
$ sum_(n=0)^infinity (t^2 A_(n,i_n)^2)/R^(2 i_n) <= sum_(n=0)^infinity (D_n^*)^2 <= 1/2-t^2. $
]
In particular the unweighted squares are summable at each fixed position $i$.

#sub[Positive density]
Suppose $d>0$. Fix $m$ so large that $(m+1)d>=2(3+2t)$. Then the second estimate of Lemma 6, applied to every $n>=m$, gives a fixed positive lower bound
$ D_n^* >= d/(4(t+2) R^m) = eta. $
The upper bound $D_n^*<=t$ was proved in §4. By Lemma 2, after increasing the starting index we have
$ d/2 <= s_(n+1)^2/(n+2)<=2d. $
Combining with §7 yields
$ eta^2/(2d R^(2i)) <= (n+2) A_(n,i)^2 <= (2t^2 R^(2i))/d. $
For fixed $i$ this proves divergence by comparison with the harmonic series. It also completes the proof of Theorem 1.

#sub[Two consequences]
For any fixed $i$, a second criterion is
$ d=0 quad <==> quad liminf_(n -> infinity) (n+2) A_(n,i)^2=0. $
Indeed, a strictly positive lower limit contradicts summability. Conversely, the bound in the positive-density case excludes a zero lower limit.

For a moving site $i_n$, the same proof compares the weighted summand in the box with $1/((n+2)R^(4 i_n))$ from below at positive density. Therefore, whenever
$ sum_n 1/((n+2)R^(4 i_n))=infinity, $
the convergence of the weighted series in the box is equivalent to zero density.

#note[In both cases the unscaled overlap can tend to zero. The distinguishing feature is how its square accumulates over lengths.]
#pagebreak()
= 9   A derivative at the boundary

Use the one-pin charge $C=C_(n+1)$ with $u=u_(n+1)$ and $s=s_(n+1)$. Write $T=X_0$ and $J=G_0$ on these $n+1$ bits. The construction of §4 adds one more bit. Set
$ chi_n(t)=lim_(r -> 0^+) frac(B_(n+1)(t,r),r), quad Z_n^* = 1-chi_n(t). $
The star distinguishes this scalar loss from the Pauli matrix. We first show that the limit exists.

#sub[Computing the derivative without differencing]
Put $B=C+2T$ and define
#key[
$ M=B^2-s^2 I=C^2-s^2 I+4(g I-J), quad z=2M^(-1)T u, quad w=M^(-1)u. $
]
Here $M>=4t I$ in quadratic form order. Its off-diagonal entries are nonpositive, so $M^(-1)$ has nonnegative entries. For example, expand the inverse as a geometric series after subtracting $M$ from a sufficiently large multiple of the identity.

Write $v_r=(x,y)$ in blocks, with the notation of §4 for this tail. By simplicity at zero, $x -> u$, $y -> 0$. The lower block of the squared equation reads
$ M(y/r)=2T x+(W(r)-s^2-r^2)y/r. $
The ground energy increases with $r$ and testing on $(u,0)$ gives $W(r)<=s^2+r^2$. Thus $y/r -> z$. Since $B_(n+1)(t,r)=2⟨T x,y⟩$,
$ chi_n(t)=2⟨T u,z⟩, quad 0<=chi_n(t)<=1. $

The energy expansion has the same coefficient. Project the upper block of the equation on $u$ to get
$ frac(W(r)-s^2,r^2)=1-2 frac(⟨T u,y/r⟩,⟨u,x⟩) -> Z_n^*. $
Thus the first-order response of the bond determines the second-order energy cost of inserting a weakly coupled spin.

#sub[An identity for the loss]
From $(B-s I)u=2T u$ we get $(B+s I)z=u$. Pair with $u$ to find $Z_n^*=2s⟨u,z⟩$. Symmetry now gives
$ Z_n^*=4s⟨T u,w⟩. $
Also $M u=4g u-4J u<=4g u$ entrywise. Applying the inverse gives $w>=u/(4g)$ and therefore $Z_n^*>=D_n^* / g$. In particular the loss stays bounded away from zero eventually at positive density.

#note[The estimates above hold at every $t>0$. The next section uses $t>=1/8$, which corresponds to $alpha<=8/17$.]
#pagebreak()
= 10   The sixth-power criterion

#key[
  #lead[Theorem 7.] If $t>=1/8$, then $d=0$ exactly when $sum_n (Z_n^*)^6<infinity$. At a zero, for every finite $m$,
  $ sum_(n<m) (Z_n^* / 5)^6 < 1/2-t^2. $
]
By §9 it remains to control the loss at zero density. Write $f=w/u$ entrywise. We claim that
$ 3/16 sum_x u_x^2 f_x^3 <= ⟨u f^2,M w⟩=norm(w)^2. $

#sub[Proof of the moment estimate]
The symmetric matrix $A=M+(2t+4)J$ has nonpositive off-diagonal entries. Hence $⟨u f^2,A w⟩>=⟨u f^3,A u⟩$. The difference contributed by each unordered pair $x,y$ is $-A_(x y) u_x u_y (f_x^2-f_y^2)(f_x-f_y)>=0$. Also $A u=4g u+2t J u$.

For $x,y>=0$ one has
$ (2t+4)(x^2 y+y^2 x) <= 2t(x^3+y^3)+2(4g-3/16)(x y)^(3/2). $
The difference increases weakly in $t$. At $t=1/8$ set $a=x+y$, $b=sqrt(x y)$. Four times the difference is
$ (a-31/12 b)^2 (a+31/6 b)+a b^2/48+17b^3/864. $
Apply the inequality to $f_x,f_y$, multiply by $J_(x y)u_x u_y$ and sum. Use $⟨v,J v⟩<=norm(v)^2$ at $v=u f^(3/2)$. Subtracting the resulting bound on $(2t+4)⟨u f^2,J w⟩$ from the estimate for $A$ proves the claim.

#sub[From the moment to the loss]
By §4, $(C+T)^2>=s^2 I$. Indeed, $C+T$ increases the coefficient of the first spin from $t$ to $t+1$. Expanding gives
$ M=((C+T)^2-s^2 I)+(3+2t)I-2J >=(1+2t)I. $
Thus $norm(w)^2<=16/25$. Hölder applied to the pointwise product $(T u)u f$, with factors whose cubes are $(T u)u$, $(T u)^2$ and $u^2 f^3$ gives
$ ⟨T u,w⟩^3 <=⟨T u,u⟩ norm(T u)^2 sum_x u_x^2 f_x^3 <=256/75 ⟨T u,u⟩. $
Thus $(Z_n^*)^3 <= (16384/75) F_(n+1) D_n^*$. At zero density $F_(n+1)<1/2$ and $(Z_n^* / 5)^3 <= D_n^*$. Lemmas 3 and 4 finish the proof.
#pagebreak()
= 11   What would prove one transition?

Let $p$ be the first zero of $e$ on $[0,1/2]$. It exists and satisfies $0.460135<p<0.47$ [3, 4]. Increasing $t$ moves $alpha$ to the left. Put
$ b_* = 1/p-2, quad S_(t,i)(m)=sum_(n<m) A_(n,i)(t)^2. $
A single transition means $e(alpha)=0$ for every $alpha in [p,1/2]$. In these coordinates it asks for $d(t)=0$ for all $0<t<= b_*$, with the endpoint $alpha=1/2$ known separately.

#key[
  #lead[Theorem 8.] Fix any $delta>0$. There is a single transition if and only if the following condition holds for each $0<a<b<=b_*$ with $b-a<delta$.

  There are fixed positions $i,j$ and finite $c,L>=0$ such that for arbitrarily large $m$,
  $ S_(a,i)(m)<=c+L S_(b,j)(m). $
]
If the density vanishes throughout, take $L=0$ and use the convergent series at $a$. Conversely, the condition transfers convergence at $b$ to convergence at $a$, since the partial sums are nondecreasing. Starting at $b_*$, take finitely many steps of length less than $delta$ to reach any prescribed positive $a<b_*$. This proves the equivalence.

#sub[It suffices to measure just the first spin]
An eventual comparison $A_(n,0)(a)<=K A_(n,0)(b)$ with $K$ independent of $n$ would work. More generally, an injective choice of lengths $h(n)$ is allowed on the right, since a subseries of a convergent nonnegative series converges. These comparisons have yet to be established.

#sub[Using the boundary derivative]
On the part with $b>=1/8$, a different sufficient comparison for a given pair is the eventual bound
$ (Z_n^*(a))^q <= L(n+1) (Z_n^*(b))^6 $
for any fixed positive integer $q$. At a zero at $b$ the right side divided by $n+1$ is summable by Theorem 7. Positive density at $a$ would contradict this by §9 and divergence of the harmonic series. More generally, $1/(n+1)$ can be replaced after division by any nonnegative weights $w_n$ of infinite sum. A weight may vanish, discarding that measurement. This gives the same implication even when the comparison holds on only a subset of lengths.

#note[The Lean comparison theorems restrict the pairs still further by using the limiting least and greatest positive roots of the two-pin determinant. Below $1/8$ the derivative test uses a coupling-dependent exponent.]
#pagebreak()
= 12   The sign of a two-pin cut

We give the argument used in §3 to exclude a nonnegative signed value at zero density. This section and the next adapt the doubling proof in [5].

#sub[Reflection in the bit basis]
For words $x,y$ of length $m$ let
$ U_(x y)=2^(-m/2)(-1)^(sum_(i+j<m) x_i y_j). $
The binary form has ones on the antidiagonal and zeros below it, so it is nonsingular. Character orthogonality gives $U^2=I$ and $U$ is real symmetric. Flipping bit $i$ in a row gives the identity $U X_i U=P_(m-i)$, valid also for $i=m$ with $X_m=I$. In particular $U T_m U=P_m$.

Write the charge as
$ D_m=g sum_(j=0)^m P_j X_j -X_0 - sum_(j=1)^m P_(j-1) X_j -P_m. $
The transform reverses the order in each sum and exchanges the two end terms. Thus it commutes with $D_m$. It also fixes the positive unit ground vector $v$ of $D_m^2$, since the line is simple and the vacuum row of $U$ is strictly positive.

#sub[What a positive signed value supplies]
Suppose $D_m v=b_m v$ with $b_m>0$. Put $s=b_m$ and write $[A,B]_+ = A B+B A$. We shall use the following conditions at a general length $k$ for a real symmetric matrix $W$ and a number $c>0$. Here $U$ always refers to the length under consideration, and inequalities in this list are entrywise.
#key[
$ U W U=W, quad W^2>=c I, quad [T_k,W]_+ >= 0, \
  [D_k,W]_+=2s W^2 + E + U E U, quad E>=0. $
]
At $k=m$ take $W=v v^top$, $c=min_x v_x^2$ and $E=0$. In the induction it is enough that the errors are a sum of an entrywise nonnegative matrix and its reflection.

Let $z$ be the positive unit ground vector at length $k$. Taking expectations and using $U z=z$, we get
$ b_k ⟨z,W z⟩ >= s norm(W z)^2, quad norm(W z)^2>=c. $
Cauchy–Schwarz therefore gives $abs(b_k)>=s sqrt(c)$. Section 13 doubles $c$ each time the physical length $k+1$ doubles.
#pagebreak()
= 13   Doubling the test

Use the coordinates of §7, with $k$ bits on each side of the middle bit. Subscripts $l,r$ denote the two blocks. Bare $X,Z$ act on the middle bit. For brevity write $D=D_k$, $P=P_k$ and $T=T_k$. The charge at the next length is
$ D' = D_l X+Z D_r+P_l X+Z T_r-P_l T_r. $
The reflection $U'$ exchanges the two blocks, acting by $U$ on each, and applies the Hadamard transform to the middle bit. To see this, let $a,b$ be the parities of the left blocks of the row and column, with middle bits $c,f$. The part of the binary exponent in §12 involving only the left and middle bits is $a b+a f+b c+c f=(a+c)(b+f)$ modulo two. The two remaining sums pair each left block with the opposite right block. The coordinate change in §7 therefore gives exactly the stated reflection.

#sub[The new matrix]
Put $W'=W_l X+Z W_r$. It is symmetric and fixed by reflection. Its square is $W_l^2+W_r^2>=2c I$ entrywise. The left end operator is $T_l X$ in these coordinates, so its anticommutator with $W'$ equals $[T_l,W_l]_+$.

In $[D',W']_+$ the first two terms of $D'$ give the copies of $[D,W]_+$ on the two blocks. The other three terms give
$ [P_l,W_l]_+ (I-X T_r)+(I-P_l Z)[T_r,W_r]_+. $
These two terms are reflections of each other. The second is entrywise nonnegative because $I-P_l Z$ is diagonal with nonnegative entries and $[T,W]_+>=0$. Thus the conditions of §12 hold with $2c$ in place of $c$.

#sub[Passing to the limit]
After $j$ steps, $k+1=2^j(m+1)$ and $b_k^2>=s^2 2^j c$. The matrices $D_k$ and $C_k$ differ by a term of norm one, so $abs(abs(b_k)-s_k)<=1$. Lemma 2 now gives
$ d=lim_(k->infinity) b_k^2/(k+1)>= (s^2 c)/(m+1)>0. $
If $b_m=0$, first increase the length by one. Write the positive vector at $m+1$ as $(x,y)$. The first block equation gives
$ (b_(m+1)-b_m) ⟨v,x⟩ = t ⟨v,y⟩ >0. $
Hence $b_(m+1)>0$, which again implies positive density. This proves the signed criterion and completes the argument for Lemma 3.
#pagebreak()
= 14   Lean proof guide and references

#let tree = "https://github.com/Kuprel/oqm-b28/blob/b28-single-transition/"
#let dest(path, body) = link(tree+path,body)
#let ext(path, body) = dest("extensions/"+path,body)
The #link("https://github.com/Kuprel/oqm-b28/tree/b28-single-transition")[companion branch] contains the Lean sources, checkers and kernel records. In the formalization #raw("bulk t") denotes $e(1/(2+t))$ and #raw("limit t") is $d$. The test uses the nonnegative ground vector chosen in #raw("Boundary.state"). Simplicity ensures that the choice is immaterial.

#divisions((1fr,1.55fr),
  [#lab[Result]], [#lab[Selected formal proofs]],
  [Cut and strict threshold], [#ext("splice/SpliceBound.lean")[Two reflected cuts] and #ext("splice/SpliceCriterion.lean")[the equivalence]],
  [First-bond deficit], [#ext("boundary/BoundaryPair.lean")[The square-increment estimate]],
  [Theorem 5 and Lemma 6], [#ext("harnack/HarnackPair.lean")[Adjacent flips] and #ext("harnack/HarnackBlock.lean")[the density estimate]],
  [Theorem 1], [#ext("harnack/HarnackTest.lean")[Summability] and #ext("harnack/HarnackGrowth.lean")[harmonic order]],
  [Boundary derivative], [#ext("susceptibility/SusceptibilityDerivative.lean")[Right derivative] and #ext("susceptibility/SusceptibilitySignal.lean")[the loss identity]],
  [Theorem 7], [#ext("sixth/CubicMoment.lean")[Third moment] and #ext("sixth/CubicSeries.lean")[the sixth-power test]],
  [Theorem 8 and §11], [#ext("harnack/HarnackTransition.lean")[Spin comparison] and #ext("sixth/CubicComparison.lean")[derivative comparison]]
)
#v(4pt)
#small[The #ext("harnack/README.md")[single-spin guide] and the #ext("sixth/README.md")[sixth-power guide] give reproduction commands and links to the axiom lists. The checks use Lean 4.38.0-rc2 with the project's pinned Mathlib revision. No numerical enclosure of the first zero is needed for the tests.]

#sub[How to verify the two tests]
Build #raw("Kitaev.Cut.Transitions") with Lake, then run the following in the project root.
#block(fill:rgb("#f2f6f8"),inset:7pt,width:100%)[
#raw("nice -n 10 lake env python3 -B extensions/harnack/check.py")\
#raw("nice -n 10 lake env python3 -B extensions/sixth/check.py")
]
#small[Each script runs in a fresh work directory, replays its local dependencies in the kernel and audits the new statements. The two checks share some dependencies.]

#sub[References]
#set text(size:11.55pt)
#set par(leading:0.62em,spacing:0.82em)
#let cit(i,z) = grid(columns:(22pt,1fr),inset:0pt, [#lead[#i.]], z)
#cit(1,[U. Miura, K. Shimomura and K. Totsuka, _Interacting Kitaev chain with $cal(N)=1$ supersymmetry_, #link("https://doi.org/10.1103/PhysRevB.109.085141")[Phys. Rev. B *109*, 085141 (2024)].])
#cit(2,[U. Miura and K. Totsuka, _Emergent spacetime supersymmetry in an interacting Kitaev chain with explicit supersymmetry_, #link("https://doi.org/10.1103/PhysRevB.111.075136")[Phys. Rev. B *111*, 075136 (2025)].])
#cit(3,[B. Kuprel, #dest("output/pdf/kitaev-bound.pdf")[_Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain_], preprint, 24 December 2026.])
#cit(4,[B. Kuprel, #dest("output/pdf/B28-below.pdf")[_The first zero lies below 0.47 in the supersymmetric Kitaev chain_], 30 December 2026, with the #ext("neighborhood/README.md")[neighborhood theorem].])
#cit(5,[B. Kuprel, #dest("Kitaev/Cut/Doubling.lean")[Doubling a finite test] and #dest("Kitaev/Cut/Criterion.lean")[the signed criterion for positive density], Lean proofs in the companion repository.])

#note[*AI assistance.* OpenAI Codex (GPT-6) assisted with the derivations, formal proofs, verification and writing. The earlier preprint describes the assistance used in that work.]
