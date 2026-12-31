#set document(date: none, title: "Endpoint fractions in the supersymmetric Kitaev chain", author: "Brett Kuprel", keywords: ("B28", "Supersymmetry", "Kitaev chain"))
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
    #small[Brett Kuprel #h(6pt) / #h(6pt) Endpoint fractions in the Kitaev chain]
    #h(1fr)#text(font:"Lato", weight:"bold", fill:sea, size:9.5pt)[#counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 13.05pt, fill: ink, lang: "en")
#set par(leading: 0.84em, spacing: 0.96em, justify: true)
#show heading: it => block(above: 0pt, below: 13pt, text(font: "Lato", size: 18pt, fill: ink, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#show link: set text(fill:sea)
#show raw: set text(size:9.6pt)
#let divisions(cols,..items) = align(center,table(columns: cols, align:left+horizon, stroke:none,
  fill:(x,y)=> if y==0 {rgb("#dcefeb")} else if calc.even(y) {rgb("#f2f6f8")},
  inset:(x:7pt,y:5pt),..items))
#let lab(x)=text(size:9.5pt,font:"Lato",weight:"bold",x)

#block(above:0pt,below:15pt,text(font:"Lato",weight:"bold",size:24pt,fill:ink,hyphenate:false)[Endpoint fractions in the\ supersymmetric Kitaev chain])
#sans[*Brett Kuprel*] #h(1fr) #small[Stanford University]
#v(1pt)
#small[Companion to the 24 December 2026 preprint #h(1fr) #link("https://openquantumproblems.com/p/B28")[Problem B28]]
#v(6pt)
#lead[Abstract.] Consider paths on a ring with $N$ sites. Choose a path uniformly among those with a prescribed number of marks. How often does it have a single occupied site at each end? We show that these fractions recover the energy density of the interacting Kitaev chain, with an explicit error bound. A return to positive density after the first zero would force some fraction to fall by a factor proportional to $N$ as the number of marks increases. This gives a sufficient condition for a single transition that allows many decreases. We also prove two families of inequalities for the total path counts.

#sub[A finite question]
Let $e(alpha)$ be the limiting ground energy per site. Its first zero $p$ on $[0,1/2]$ satisfies $0.460135<p<0.47$ [3, 4]. The question is whether $e$ vanishes throughout $[p,1/2]$. Take $N>=3$ and the paths in §1, with $L=N^2$ steps. Write $c_j$ for the number with $j$ marks and $d_j$ for the number among these with one occupied site at each end. The two sites may differ. Set $r_j=d_j/c_j$.

#key[
  #lead[Theorem 1.] Suppose there exist $0<alpha<beta<1/2$ with $e(alpha)=0$ and $e(beta)>0$. Fix a positive integer $q>9/e(beta)$. For every $N>=q+1$ there are indices $0<=i<j<=N^2$ such that
  $ q r_i > (N-1) r_j. $
  Consequently, to prove a single transition it suffices that for each positive integer $q$ there be a size $N>=max(3,q)$ with
  $ q d_i c_j <= N d_j c_i quad (0<=i<j<=N^2). $
]
All fractions are positive. The second condition holds if the largest factor of decrease is $o(N)$ along an unbounded sequence. The distinction between $N$ and $N-1$ disappears by using $2q$ in the second test. Section 5 proves the result.

#note[*Status.* Lean verifies the implications and the unconditional estimates. The integer tests in §10 concern finitely many sizes. The hypothesis at unbounded sizes and the single-transition question remain open.]
#pagebreak()
= 1   A walk on odd configurations

The model of Miura, Shimomura and Totsuka [1, 2] uses two families of Majorana operators $beta_i,gamma_i$. Each family has anticommutators $2delta_(i j)$ and the cross anticommutators vanish. With periodic subscripts,
$ Q &= sum_(i=0)^(N-1) ((1-alpha)beta_i+"i"alpha beta_i beta_(i+1) gamma_i), \
 H &= Q^2/2, quad E_N(alpha)=min "spec" H, quad e(alpha)=lim_(N->infinity) E_N(alpha)/N. $
The finite-size estimate from [3] and its surface bound give $abs(E_N-N e)<=sqrt(2)alpha$. The density is continuous, $e(0)=1/2$ and $e(1/2)=0$.

#sub[The counting rule]
A configuration has an odd number of occupied sites. There are $M=2^(N-1)$ configurations. Start anywhere. At each step choose a site $i$. A flip toggles the occupations at $i+1$ and $i+2$. A stay changes nothing.
#divisions((1fr,1fr,2.2fr),
 [#lab[Site $i$]], [#lab[Ordinary]], [#lab[Marked]],
 [Occupied], [Flip], [Flip],
 [Empty], [Stay], [Flip, or stay in either of two ways])
Each choice of a site and a move counts separately. Every ordinary move has a marked copy. Let $K(s)$ be the sum over sites of the resulting transition matrices, giving each marked choice weight $s$ and each ordinary choice weight 1. A flip leaves the chosen site unchanged, so $K$ is symmetric. Let $bold(1)$ be the all-ones vector and $q$ the indicator of configurations with exactly one occupied site. We use $q$ for a vector only in §§1–2.
$ P_L(s) &= bold(1)^top K(s)^L bold(1)=sum_(j=0)^L c_j s^j, \
  D_L(s) &= q^top K(s)^L q=sum_(j=0)^L d_j s^j. $
Indeed each monomial records one path. To see $c_j>=d_j>0$, start with one occupied site and choose stays at an empty site, marking any $j$ of them.

#sub[An example]
At $N=3$, a single step has $P_1=12+24s$. From a single occupation, choosing the occupied site creates three occupations. At either empty site all four choices preserve a single occupation. This yields $D_1=6+18s$, with $r_0=1/2$ and $r_1=3/4$.
#pagebreak()
= 2   Where one step loses weight

Fix $0<alpha<1/2$ and set $s=(1-2alpha)/(2alpha)$, $F=N(1+s)^2$. With the real sign convention in [3], a diagonal choice of signs identifies the odd sector with a space indexed by the configurations in §1. Write $J$ for this embedding. The row formula and the positive ground state give [3, 5]
$ H J = J (N/2 I - 2alpha^2 K), quad
  rho = 1 - (2E_N)/N = lambda_"max"(K/F). $
In particular $0<rho<=1$ and $K/F$ has a strictly positive eigenvector for $rho$.

#key[
  #lead[Lemma 2 (return identity).] For every length $L>=0$,
  $ N(1+s)^2 P_L(s) = P_(L+1)(s)+M s^2 D_L(s). $
  The identity holds coefficient by coefficient over the natural numbers.
]
#lead[Proof.] Use the unnormalized duality $U$ of the ring and the vacuum $b$ with no occupations. We need the following identities. Section 11 points to their derivations in Lean.
$ U Q &= Q U, quad U^2=M I, quad U b=J bold(1), quad Q b=(1-2alpha)J q, \
 b^* U J v &= bold(1)^top v, quad b^* Q J v=(1-2alpha)q^top v. $
First $Q U J bold(1)=Q U^2 b=M(1-2alpha) J q$. Now $H$ commutes with $Q U$. By the row formula $J K=(N I-2H) J/(4alpha^2)$, so applying $((N I-2H)/(4alpha^2))^L$ to both sides gives
$ Q U J K^L bold(1) = M(1-2alpha) J K^L q . $
Apply $b^* Q$ on the left. Use $Q^2=2H$ and commute $U$ past $H$ to obtain
$ N P_L - 4alpha^2 P_(L+1) = M(1-2alpha)^2 D_L . $
Divide by $4alpha^2$. This holds for every positive real $s$, hence as a polynomial identity. #h(1fr)$square.stroked$

#sub[A probability and an energy]
Write $Z_L=P_L/F^L$ and $g_L=Z_(L+1)/Z_L$. The chance of single occupation at both ends under the path weights is $D_L/P_L$. A useful normalization is
$ f_(N,L)(alpha)= M/N D_L/P_L, quad (1-2alpha)^2 f_(N,L)(alpha)=1-g_L . $
For example, the coefficient of $s^(L+2)$ in Lemma 2 gives $M d_L=N c_L$. Thus $(M/N) r_L=1$ independently of $L$. At the other extreme $r_0$ is $N/M$ times the probability of a return to the set of single occupations in $L$ ordinary steps, starting uniformly in that set.
#pagebreak()
= 3   Approximating the spectral radius

The ratio $g_L$ uses only two consecutive path sums. The first task is to control the product of two such ratios. Put $W=K/F$. For an even length $2k$ define
$ u=g_(2k), quad v=g_(2k+1), quad z=sqrt(u v)
   =sqrt(Z_(2k+2)/Z_(2k)). $
All three are positive. As $W$ is symmetric and entrywise nonnegative, its spectrum is in $[-rho,rho]$. With $w=W^k bold(1)$, we have
$ u=(w^top W w)/(w^top w) <= rho, quad z^2=(norm(W w)^2)/(norm(w)^2)<=rho^2 . $

#sub[The product estimate]
#lead[Lemma 3.] If $m>=1$ is an integer and $N m<=2k$, then $m(rho-z)<=1$.

#lead[Proof.] For any $j>=0$, Cauchy–Schwarz applied to $W^j bold(1)$ and $W^(j+2) bold(1)$ gives
$ Z_(2j+2)^2 <= Z_(2j) Z_(2j+4). $
Divide by $Z_(2j) Z_(2j+2)$. Thus $Z_(2j+2)/Z_(2j)$ is nondecreasing in $j$, and is bounded by $z^2$ for $0<=j<k$. On the other hand, the projection of $bold(1)$ on a positive unit eigenvector for $rho$ has length at least 1. For the lower bound keep just this component in the squared norm $norm(W^k bold(1))^2$. For the upper bound multiply the ratio estimates to get
$ rho^(2k) <= Z_(2k) <= Z_0 z^(2k) <= 2^N z^(2k). $
Since $rho/z>=1$, replacing the exponent $2k$ by $N m$ and taking an $N$th root gives $(rho/z)^m<=2$. Bernoulli’s inequality gives $(1+1/m)^m>=2$, so $m(rho-z)<=z<=1$. #h(1fr)$square.stroked$

#sub[Why control the two ratios separately?]
Lemma 2 gives $v<=1$. At once $u v=z^2<=u<=rho$. This already controls the size of $1-u$, since
$ 1-rho <=1-u<=1-z^2<=2(1-rho)+2/m. $
For the location of the zero set this is useful. To recover a positive energy density accurately, the factor 2 must be addressed. If the spectrum is close to $-rho$ as well as $rho$, $z$ can be very accurate even when $u$ and $v$ are far apart. To see the obstacle, imagine that the spectrum consists of $rho$ and $-rho$. Then $z=rho$ for any initial vector, while $u$ depends on how that vector splits between the two eigenspaces. A local estimate for the negative part of the spectrum resolves the issue for this walk.
#pagebreak()
= 4   One length of either parity

#key[
#lead[Theorem 4.] For $0<alpha<1/2$, integers $1<=m<=N$ and any $L>N m$,
$ abs((1-2alpha)^2 f_(N,L)(alpha) -2 e(alpha)) <= 9/m. $
No ordering assumption on $r_j$ enters the bound.
]
#lead[Proof.] At site $i$, let $A_i$ be the ordinary move and $X_i$ the unconditional flip of the two following bits. Let $Z_i$ multiply by $+1$ at an empty site and $-1$ at an occupied site. In the order of quadratic forms,
$ K &⪰ (1+s) sum_i A_i, quad 2 A_i ⪰ Z_i+X_i, \
 Z_i + X_(i-1)& ⪰ -10/7 I. $
The first difference sums the extra choices $s(I+X_i)$ on empty sites. The second is $I-X_i$ on empty sites and $I+X_i$ on occupied ones. For the last inequality, $X_(i-1)$ swaps two configurations on which $Z_i$ has opposite signs. On each pair the sum squares to $2 I$ and $sqrt(2)<10/7$.

Put $d=5N(1+s)/(7F)$. Summing gives $W ⪰ -d I$. Every row of $W$ sums to at least $N(1+s)/F$. Since all the entries of $W^L bold(1)$ are nonnegative, $g_L$ is a weighted average of row sums. In the notation of §3,
$ 7d <= 5u <= 5rho. $
The two factors in $(rho I-W)(W+d I)$ commute and are positive semidefinite. Evaluate their product on $w=W^k bold(1)$ and divide by $norm(w)^2$ to get
$ z^2 <= (rho-d)u+rho d. $
This one inequality gives both $(rho-d)(rho-u)<=rho^2-z^2$ and $u(v-rho)<=d(rho-u)$. As $rho-d>=2rho/7$ and $rho^2-z^2<=2rho(rho-z)$, the first bounds the error in $u$. For $v$ use $d/u<=5/7$ in the second inequality and $rho v>=z^2$ for the opposite direction. Together
$ 0<=rho-u<=7(rho-z), quad -2(rho-z)<=v-rho<=5(rho-z). $
Take $k=floor(L/2)$. Then $2k>=N m$ and Lemma 3 gives $abs(rho-g_L)<=7/m$. By §2, this bounds the difference between $(1-2alpha)^2 f_(N,L)$ and $2 E_N/N$. The surface bound of §1 contributes at most $2/N<=2/m$. #h(1fr)$square.stroked$
#pagebreak()
= 5   How far the fractions can fall

For a fixed row, $D_L/P_L$ is the mean of $r_j$ with positive weights $c_j s^j$. A larger value of $s$ puts relatively more weight on higher indices. We quantify this when the $r_j$ may sometimes decrease.

#lead[Lemma 5.] Let $1<=q<=m$ be integers, $0<alpha<beta<1/2$, and suppose $q r_i<=m r_j$ whenever $i<j$. Then
$ q f_(N,L)(beta) <= m f_(N,L)(alpha). $
#lead[Proof.] Put $x=s(beta)$ and $y=s(alpha)$, so $0<x<y$. Multiply the claim by the positive denominators, cancel $M/N$, and expand. For each $i<j$, set
$ A=c_i d_j, quad B=c_j d_i, quad U=x^i y^j, quad V=x^j y^i . $
The terms with indices $(i,j)$ and $(j,i)$ contribute the following amount to the right side minus the left side,
$ m (A U+B V)-q(B U+A V) = (m A-q B)(U-V)+(m-q)(A+B)V. $
Both summands are nonnegative, as are the diagonal terms. #h(1fr)$square.stroked$

#sub[Proof of Theorem 1]
Assume $e(alpha)=0$ and the hypothesis of Lemma 5. If $m<=N$ and $L>N m$, apply Theorem 4 at precision $m$ for $alpha$ and at precision $q$ for $beta$. By $1-2beta<1-2alpha$ and nonnegativity,
$ 2q e(beta) &<= 9 + q(1-2beta)^2 f_(N,L)(beta) \
     &<= 9 + m(1-2alpha)^2 f_(N,L)(alpha) <= 18. $
If $q>9/e(beta)$, this is impossible. Take $m=N-1$ and $L=N^2$. Some pair must violate the hypothesis of Lemma 5. Now suppose the integer test on page 1 holds. Apply it with $2q$. At the size it supplies, $N>=2q>=q+1$ and every $i<j$ satisfies
$ q r_i <= (N/2) r_j <=(N-1)r_j. $
This contradicts the necessary decrease. Apply it with $alpha=p$ and use $e(1/2)=0$ to conclude. #h(1fr)$square.stroked$

#key[
#lead[Corollary 6.] If for each integer $m>=1$ there are $N>=m$ and $L>N m$ with $r_0<=dots.c<=r_L$, then $e(alpha)/(1-2alpha)^2$ is nonincreasing on $(0,1/2)$. Thus $e$ itself is nonincreasing there.
]
Indeed, take $q=m$ in Lemma 5. Let $m$ tend to infinity and use Theorem 4 at both parameters. The last assertion uses nonnegativity and the decrease of $(1-2alpha)^2$. Neither conclusion requires $L$ to have a specified parity.
#pagebreak()
= 6   An alternative using only total counts

For the rest of the note, make length explicit in the subscripts. Write $c_(k,j)$ and $d_(k,j)$ for the counts at length $k$, setting both to zero outside $0<=j<=k$. Put $a_k=M N^k=c_(k,0)$. The differences
$ R_j(k) = ((2k-j)c_(k,j)-(j+1)c_(k,j+1))/a_k $
compare successive values of $c_(k,j)\/binom(2k,j)$. Nonnegative differences mean this sequence is nonincreasing.

#key[
#lead[Theorem 7.] For every $N>=3$ and $k>=0$, $R_0(k)=0$ and
$ R_j(k)>0 quad (1<=j<=k, quad j<=5 " or " 12j>=11k). $
If $R_j(N^2)>=0$ also holds at the remaining indices for arbitrarily large $N$, then $e$ is nonincreasing on $[0,1/2]$.
]

#lead[Proof of the implication.] The sum $a_k sum_j R_j(k) s^j$ equals $2k P_k-(1+s) P_k'$. When all the differences are nonnegative, differentiating shows that $Z_k=P_k/(N^k(1+s)^(2k))$ is nonincreasing for $s>0$. This is the total count criterion in [5]. In fact,
$ rho^k <= Z_k <= M rho^k. $
For the lower bound take a positive unit eigenvector $v$ of $W$. Then $0<=v<=bold(1)$ entrywise, so $v^top W^k v<=Z_k$ by entrywise nonnegativity. For the upper bound use $norm(W)<=rho$. Along the given sizes, take $k=N^2$. Since $M^(1/k)->1$ and $rho->1-2e(alpha)$, the $k$th roots of $Z_k$ tend to $1-2e(alpha)$. Recall that $s$ decreases as $alpha$ increases. The asserted monotonicity follows in the interior and extends by continuity. #h(1fr)$square.stroked$

#sub[The difference recurrence]
Set $b_j(k)=d_(k,j)/N^(k+1)$ and write $Delta R_j=R_j(k+1)-R_j(k)$, suppressing $k$ on the right. Lemma 2 gives
$ Delta R_0 &= 0, quad Delta R_1=2b_0, \
 Delta R_j &=2 R_(j-1)+R_(j-2)+(j+1)b_(j-1)-(2k+2-j)b_(j-2) quad (j>=2). $
To verify this, write $A_k=P_k/a_k$ and $B_k=D_k/N^(k+1)$. Lemma 2 says $A_(k+1)=(1+s)^2 A_k-s^2 B_k$. Substitute this into $2(k+1)A_(k+1)-(1+s)A_(k+1)'$ and compare coefficients. Initially $R_j(0)=0$ for all $j$. Hence $R_0=0$ and $R_1(k)>0$ at every positive length. The other indices are treated in §§7–9.
#pagebreak()
= 7   Controlling paths with few marks

#sub[An average over shorter returns]
Let $T=K(0)/N$. Each ordinary move permutes configurations, so $T$ is a symmetric stochastic matrix with $norm(T)=1$. Write $h$ for the indicator of a single occupation. For $2i<=k$,
$ b_0(k)=(T^i h)^top T^(k-2i)(T^i h) \/ N <= norm(T^i h)^2 \/ N=b_0(2i). $
At least half of the integers in $[0,k)$ are even. Summing the first nonzero recurrence and using $b_0<=1$ shows that
$ k b_0(k) <= R_1(k)=2 sum_(i=0)^(k-1)b_0(i) <= 2k. $
For $k>=2$ we have $R_1>=10/3$, since $b_0(0)=1$ and staying at one of the empty sites gives $b_0(1)>=(N-1)/N>=2/3$.

#sub[Separating the extra moves]
At an empty site designate one of the marked stays as the copy of the ordinary move. The extra moves are the other stay and the flip. Let $h_i$ be the number of paths from single occupation to single occupation using exactly $i$ extra moves, all other steps ordinary, divided by $N^(k+1)$. There are at most two extra choices per site. Choosing which ordinary moves become marked copies gives
$ b_j=sum_(i=0)^j binom(k-i,j-i) h_i, quad h_0=b_0, quad 0<=h_i<=2^i binom(k,i). $
Omit terms with $i>k$. On substitution, for $k>=2$ we have
$ Delta R_2 &=2R_1+k b_0+3h_1, \
 Delta R_3 &=2R_2+(R_1-k b_0)+(2k-3)h_1+4h_2 >= 2R_2. $

#sub[Starting the induction]
Write $t_j=c_(j,j)/a_j$. The marked step matrix is symmetric, so applying Cauchy–Schwarz to the two halves of a walk gives $t_(2j)>=t_j^2$. Also $t_(j+1)>=t_j$ by extending at any site and $t_1=2$ by counting. Since $R_j(j)=j t_j$, we have $R_2(2)>=8$, $R_4(4)>=64$ and $R_5(5)>=80$.

By induction on $k>=2$,
$ R_2 &>= (k-1) max(R_1,20/3), \
 R_3 &>= (k-1)(k-2) max(R_1/2,20/3). $
For the bounds involving $R_1$, the increments of the targets are $R_1+2k b_0$ and $(k-1)(R_1+k b_0)$, respectively. Both are covered by the displayed estimates. For the constant bounds use $2R_1>=20/3$ and then $2R_2>=40(k-1)/3$.
#pagebreak()
= 8   The fourth and fifth comparisons

At index four the return terms can have a negative net contribution. The estimate from shorter returns allows us to control that loss. For $k>=4$ the expansion in §7 gives
$ Delta R_4 &= 2R_3+R_2 - k(k-1)(k+4)/6 b_0 \
 &quad + (k-1)(k-6)/2 h_1 + (3k-8)h_2 + 5h_3 \
 &>= 5/3 R_3 + (k-1)(k-6)/2 h_1. $
For the last line use $k b_0<=R_1$, $R_2>=(k-1)R_1$ and $2R_3>=(k-1)(k-2)R_1$. Since $h_1<=2k$, the last term costs at most 24 at $k=4$ and 20 at $k=5$. Together with §7 this gives $3 R_4(5)>=320$ and $R_4(6)>=220$.

#sub[Two cubic lower bounds]
Put $G=(k-1)(k-2)(k-3)$. We claim
$ 6R_4>=G R_1 quad (k>=4), quad 5R_4>=18 G quad (k>=6). $
The starting values through six follow from the preceding bounds and $R_1<=2k$. For $k>=6$, use $Delta R_4>=5 R_3/3$. The increment of $G R_1$ is $(k-1)(k-2)(3 R_1+2k b_0)<=10 R_3$. Also $18 Delta G=54(k-1)(k-2)<=25 R_3/3$. This proves both bounds by induction and in particular gives $R_4>0$.

#sub[One further step]
At index five the coefficient of $h_1$ in $12 Delta R_5$ is $-18(k-1)(k-2)$. Bound $h_1$ by $2k$ and discard the nonnegative terms in $h_3,h_4$. For $k>=5$,
$ 12 Delta R_5 >= {} &24R_4+12R_3-k(k-1)(k-2)(k+3)b_0 \
 &-36k(k-1)(k-2)+12(k-6)(k-2) h_2 . $
At $k=5$, use $b_0<=1$ and $h_2<=40$ to obtain $3R_5(6)>=100$. At $k=6$, use $b_0<=1$, $R_3>=400/3$ and $R_4>=220$ to find $12 Delta R_5>=1480$. For $k>=7$ we have
$ (k-1)(k-2)(k+3) k b_0 <= 6R_4+12R_3. $
Indeed, split $k+3=(k-3)+6$ and use $k b_0<=R_1$ together with the bounds for $R_4$ and $R_3$. Consequently
$ 12 Delta R_5 &>= 18R_4-36k(k-1)(k-2) \
 &>= (36/5)(k-1)(k-2)(4k-27)>0. $ This proves the first range in Theorem 7.
#pagebreak()
= 9   Removing one mark

We prove a bound that applies to any number of marks, then specialize it to the last twelfth. Fix $1<=m<=k$. The desired bound is
$ m c_(k,m) < 13(k-m+1)c_(k,m-1). $
Give a marked flip at an occupied site cost 2, either marked stay at an empty site cost 1 and a marked flip at an empty site cost 0. Let $r$ denote total cost. Summing over paths with $m$ marks gives
$ sum r = 2(k-m+1)c_(k,m-1). $
Indeed, start with $m-1$ marks, choose an ordinary step and mark the same move. There is one choice of cost 2 or two of cost 1 each. A move of cost 0 cannot arise in this count.

#sub[An upper bound using the costs]
Let $B=M N^k binom(k,m)$. Fix the site sequence and the marked positions. At each marked step the outgoing weights with parameter $a>=0$ sum to either $exp(-2a)$ or $1+2exp(-a)$. Consequently
$ sum exp(-a r) <= B(1+2exp(-a))^m. $
Apply $1+t-a r<=exp(t-a r)$ and sum to obtain
$ (1+t)c_(k,m)-2a(k-m+1)c_(k,m-1)<= exp(t) B (1+2exp(-a))^m. $

#sub[The geometric mean gives a lower bound]
Again fix the sites and marked positions. Start every configuration at weight one. An ordinary move permutes weights. A marked move at an occupied site swaps two weights. At an empty site the weights $x,y$ on a pair become $2x+y,2y+x$. Their product is
$ (2x+y)(2y+x)=9x y+2(x-y)^2>=9x y. $
Exactly half the configurations are empty at the chosen site. Hence each mark multiplies the geometric mean by at least $sqrt(3)$. The arithmetic mean dominates the geometric mean. Summing over the choices gives $c_(k,m)>=B sqrt(3)^m$.

#sub[Combining the estimates]
Take $b=log(6/5)$, $a=13b$ and $t=2m b$. Exact arithmetic gives
$ 1+2exp(-a)<=19/16, quad exp(2b) (19/16)<12/7<sqrt(3). $
The right side of the upper bound is strictly below $c_(k,m)$. Cancel this count and divide by $2b$ to get the stated bound. For $j=m-1$ and $12j>=11k$, use $13(k-j)<=2k-j$. At $j=k>0$, $R_k(k)>0$ directly. This completes Theorem 7. #h(1fr)$square.stroked$
#pagebreak()
= 10   What happens on finite rings?

The figure shows the scaled fractions $(M/N)r_j$ at even length $L=N^2+(N mod 2)$. The last fraction is exactly 1 by Lemma 2. At the other end, for $N=3$ and $L=10$, the counts are $c_0=236196$, $d_0=132861$, giving a scaled fraction of $44287/59049$.

#block(width:100%,height:226pt,above:9pt,below:7pt)[
 #let curves = (
    (0.750004234, 0.768749682, 0.788310129, 0.808801323, 0.830376076, 0.853225831, 0.877601972, 0.903841232, 0.932421390, 0.964055293, 1.000000000),
    (0.192103769, 0.215286450, 0.239430212, 0.264379485, 0.289977416, 0.316070656, 0.342513296, 0.369169856, 0.395917293, 0.422646131, 0.449260823, 0.475679508, 0.501833335, 0.527665476, 0.553129984, 0.578190568, 0.602819382, 0.626995858, 0.650705635, 0.673939582, 0.696692939, 0.718964561, 0.740756266, 0.762072273, 0.782918736, 0.803303336, 0.823234948, 0.842723361, 0.861779042, 0.880412944, 0.898636343, 0.916460709, 0.933897599, 0.950958565, 0.967655085, 0.983998506, 1.000000000),
    (0.026417865, 0.030650610, 0.035339073, 0.040498855, 0.046142476, 0.052279105, 0.058914347, 0.066050114, 0.073684559, 0.081812102, 0.090423519, 0.099506118, 0.109043973, 0.119018214, 0.129407367, 0.140187723, 0.151333733, 0.162818409, 0.174613723, 0.186690993, 0.199021252, 0.211575581, 0.224325416, 0.237242818, 0.250300698, 0.263473010, 0.276734904, 0.290062840, 0.303434676, 0.316829717, 0.330228743, 0.343614012, 0.356969242, 0.370279580, 0.383531554, 0.396713017, 0.409813085, 0.422822065, 0.435731386, 0.448533522, 0.461221921, 0.473790927, 0.486235717, 0.498552223, 0.510737072, 0.522787524, 0.534701409, 0.546477077, 0.558113343, 0.569609440, 0.580964977, 0.592179897, 0.603254441, 0.614189110, 0.624984640, 0.635641971, 0.646162220, 0.656546660, 0.666796697, 0.676913854, 0.686899750, 0.696756089, 0.706484643, 0.716087240, 0.725565755, 0.734922098, 0.744158207, 0.753276039, 0.762277564, 0.771164756, 0.779939593, 0.788604047, 0.797160083, 0.805609654, 0.813954698, 0.822197134, 0.830338865, 0.838381767, 0.846327696, 0.854178479, 0.861935921, 0.869601795, 0.877177848, 0.884665798, 0.892067332, 0.899384108, 0.906617754, 0.913769867, 0.920842015, 0.927835733, 0.934752529, 0.941593878, 0.948361227, 0.955055993, 0.961679563, 0.968233297, 0.974718525, 0.981136548, 0.987488641, 0.993776052, 1.000000000),
    (0.003218197, 0.003627835, 0.004085130, 0.004594213, 0.005159380, 0.005785083, 0.006475914, 0.007236583, 0.008071900, 0.008986754, 0.009986085, 0.011074862, 0.012258049, 0.013540580, 0.014927326, 0.016423066, 0.018032451, 0.019759976, 0.021609944, 0.023586438, 0.025693291, 0.027934054, 0.030311974, 0.032829965, 0.035490589, 0.038296033, 0.041248099, 0.044348184, 0.047597275, 0.050995940, 0.054544327, 0.058242166, 0.062088768, 0.066083038, 0.070223484, 0.074508229, 0.078935025, 0.083501279, 0.088204067, 0.093040156, 0.098006032, 0.103097924, 0.108311824, 0.113643523, 0.119088627, 0.124642591, 0.130300742, 0.136058303, 0.141910421, 0.147852187, 0.153878662, 0.159984894, 0.166165944, 0.172416898, 0.178732889, 0.185109109, 0.191540828, 0.198023400, 0.204552281, 0.211123033, 0.217731336, 0.224372995, 0.231043945, 0.237740253, 0.244458127, 0.251193917, 0.257944113, 0.264705351, 0.271474408, 0.278248208, 0.285023814, 0.291798431, 0.298569401, 0.305334203, 0.312090446, 0.318835872, 0.325568346, 0.332285856, 0.338986509, 0.345668525, 0.352330236, 0.358970078, 0.365586591, 0.372178413, 0.378744274, 0.385282997, 0.391793488, 0.398274736, 0.404725809, 0.411145848, 0.417534066, 0.423889742, 0.430212220, 0.436500904, 0.442755256, 0.448974791, 0.455159076, 0.461307727, 0.467420405, 0.473496815, 0.479536701, 0.485539848, 0.491506075, 0.497435235, 0.503327215, 0.509181929, 0.514999320, 0.520779358, 0.526522038, 0.532227377, 0.537895413, 0.543526205, 0.549119831, 0.554676386, 0.560195981, 0.565678743, 0.571124812, 0.576534341, 0.581907495, 0.587244453, 0.592545399, 0.597810531, 0.603040053, 0.608234179, 0.613393128, 0.618517128, 0.623606411, 0.628661217, 0.633681788, 0.638668372, 0.643621222, 0.648540593, 0.653426743, 0.658279935, 0.663100431, 0.667888498, 0.672644402, 0.677368415, 0.682060804, 0.686721843, 0.691351801, 0.695950953, 0.700519569, 0.705057922, 0.709566285, 0.714044929, 0.718494126, 0.722914146, 0.727305260, 0.731667735, 0.736001841, 0.740307844, 0.744586008, 0.748836600, 0.753059880, 0.757256110, 0.761425550, 0.765568457, 0.769685088, 0.773775696, 0.777840535, 0.781879855, 0.785893904, 0.789882929, 0.793847174, 0.797786883, 0.801702296, 0.805593651, 0.809461184, 0.813305131, 0.817125722, 0.820923188, 0.824697756, 0.828449652, 0.832179100, 0.835886321, 0.839571533, 0.843234954, 0.846876798, 0.850497277, 0.854096603, 0.857674983, 0.861232623, 0.864769727, 0.868286497, 0.871783133, 0.875259830, 0.878716786, 0.882154194, 0.885572243, 0.888971124, 0.892351024, 0.895712127, 0.899054617, 0.902378674, 0.905684477, 0.908972203, 0.912242028, 0.915494124, 0.918728662, 0.921945812, 0.925145741, 0.928328614, 0.931494595, 0.934643846, 0.937776527, 0.940892796, 0.943992808, 0.947076720, 0.950144683, 0.953196849, 0.956233367, 0.959254385, 0.962260049, 0.965250504, 0.968225891, 0.971186353, 0.974132029, 0.977063057, 0.979979573, 0.982881712, 0.985769608, 0.988643392, 0.991503195, 0.994349146, 0.997181373, 1.000000000))
 #let colours = (gold,rgb("#865394"),rgb("#2768a2"),sea)
 #let xx(x) = 36pt+342pt*x
 #let yy(y) = 186pt-160pt*y
 #let point(x,y) = (xx(x),yy(y))
 #place(top+left,dx:36pt,dy:0pt,lab[Scaled fraction of paths with single occupations at both ends])
 #for i in range(6){
    let t=i/5
    place(top+left,line(start:point(0,t),end:point(1,t),stroke:0.5pt+rule))
    place(top+left,line(start:point(t,1),end:point(t,0),stroke:(paint:rule,thickness:0.5pt,dash:"dotted")))
    place(top+left,dx:0pt,dy:yy(t)-5pt,box(width:28pt,align(right,small(str(t)))))
    place(top+left,dx:xx(t)-14pt,dy:194pt,box(width:28pt,align(center,small(str(t)))))
 }
 #for (a,curve) in curves.enumerate(){
    let count=curve.len()-1
    for j in range(count){
      place(top+left,line(start:point(j/count,curve.at(j)),end:point((j+1)/count,curve.at(j+1)),stroke:(thickness:1.7pt,paint:colours.at(a),cap:"round")))
    }
    let y=80pt+a*18pt
    place(top+left,dx:390pt,dy:y,line(length:14pt,stroke:2pt+colours.at(a)))
    place(top+left,dx:409pt,dy:y - 5pt,text(font:"Lato",fill:colours.at(a),size:10.0pt,weight:"bold")[N = #((3,6,10,15).at(a))])
 }
 #place(top+left,dx:36pt,dy:211pt,box(width:342pt,align(center,lab[Fraction of steps marked  $j/L$])))
]
#small[*Figure 1.* Lines join consecutive values. Only the plot uses rounding. All comparisons use cross-products of the full integer counts.]

#sub[Three checks]
Here $L$ is as above. In the first two rows, $k$ runs from 1 through $N^2$. For the total counts the equality at index zero is checked separately and the trivial top index is omitted.
#divisions((2.6fr,1fr,1.05fr),
 [#lab[Test]], [#lab[Sites]], [#lab[Strict cases]],
 [Endpoint fractions at every $k$], [3–18], [217,216],
 [Total counts at every $k$], [3–19], [280,092],
 [Endpoint fractions at $L$ and $L+1$], [3–21], [6,651])
Every listed comparison was strict in the predicted direction. The tests overlap. The 885 cases at 21 sites in the last row concern lengths 442 and 443 only.

#sub[Counting method]
Group configurations by rotation. Pack each polynomial into one integer using a power of two greater than $M(4N)^(L+2)$ as the base. There are at most $4N$ choices per step including both types, so the coefficients fit without carries. Compute the free rows by integer matrix multiplication, then use Lemma 2 to recover the endpoint counts. Direct counts on all configurations check the results through nine sites. A separate computation from both ends verifies all the plotted counts.
#pagebreak()
= 11   Proof guide and references

#let tree = "https://github.com/Kuprel/oqm-b28/blob/fe5ed8f286beb0cad77449aaa0fbd1eec3da15f9/"
#let dest(path, body) = link(tree+path,body)
#let ext(path, body) = dest("extensions/"+path,body)
#let fracproof(t,body) = ext("fraction/Fraction"+t+".lean",body)
#let ret(t,body) = ext("returns/Return"+t+".lean",body)
#let fw(t,body) = ext("forward/Forward"+t+".lean",body)
#let term(t,body) = ext("terminal/Terminal"+t+".lean",body)
The links point to a fixed revision of the proofs and records. Lean uses $n=N-3$ and encodes an occupation as bit zero. The numerical programs use a set bit for an occupation.
#set text(size:12.1pt)
#divisions((1fr,2.15fr),
 [#lab[Result]], [#lab[Lean sources]],
 [Theorem 1], [#fracproof("Transfer")[Energy after a zero] and #fracproof("Square")[square lengths]],
 [Chain and walk], [#dest("Kitaev/PeriodicRows.lean")[Gauge], #ext("surface/SurfaceRing.lean")[surface estimate], #ext("survival/SurvivalCount.lean")[counts] and #ext("survival/SurvivalState.lean")[positive eigenvector]],
 [Lemma 2], [#ext("single/RingCommutation.lean")[Duality], #ret("Vacuum")[vacuum], #ret("Exchange")[exchange], #ret("Balance")[balance] and #ret("Counts")[coefficients]],
 [Lemma 3], [#ext("endpoint/EndpointStep.lean")[Two steps] and #ext("endpoint/EndpointEnvelope.lean")[product estimate]],
 [Theorem 4], [#fracproof("Local")[Local bound], #fracproof("Rate")[row sums], #fracproof("Moment")[moment bound] and #fracproof("Limit")[accuracy]],
 [Lemma 5, Corollary 6], [#fracproof("Drops")[Paired terms] and #fracproof("Order")[monotonicity]],
 [Theorem 7, §§6–8], [#ext("survival/SurvivalLimit.lean")[Limit], #fw("History")[earlier lengths], #fw("Gain")[growth], #fw("Four")[four], #fw("Five")[five] and #fw("Conclusion")[assembly]],
 [Theorem 7, §9], [#term("Lower")[Geometric mean], #term("Estimate")[weighted count] and #term("Twelfth")[constants]]
)
#sub[Reproduction]
From the repository root with the base project built in Lean 4.38.0-rc2, run
#block(fill:rgb("#f2f6f8"),inset:7pt,width:100%)[
#raw("set -e\nfor d in survival returns endpoint forward terminal fraction\ndo\n  nice -n 10 lake env python3 -B extensions/\"$d\"/check.py\ndone",block:true)
]
#small[See the #fracproof("Audit")[axiom audit] and #ext("fraction/records/replay.log")[independent replay]. Section 10 uses the #ext("pathgap/packed.cpp")[GMP program] and #ext("fraction/small.py")[direct check]. Use the #ext("fraction/README.md")[fraction guide] with #raw("--chart 3 6 10 15") to regenerate Figure 1’s counts. The #ext("fraction/midpoint.py")[midpoint program] verifies #ext("fraction/records/midpoint.log")[1,255 count pairs] by taking squared norms at length $L/2$. The records cover #ext("fraction/records/ratios.log")[all short rows], #ext("survival/records/counts.log")[total counts] and #ext("endpoint/records/fractions.log")[two selected lengths].]

#sub[References]
#set text(size:11.55pt)
#set par(leading:0.62em,spacing:0.82em)
#let cit(i,z) = grid(columns:(22pt,1fr),inset:0pt, [#lead[#i.]], z)
#cit(1,[U. Miura, K. Shimomura and K. Totsuka, _Interacting Kitaev chain with $cal(N)=1$ supersymmetry_, #link("https://doi.org/10.1103/PhysRevB.109.085141")[Phys. Rev. B *109*, 085141 (2024)].])
#cit(2,[U. Miura and K. Totsuka, _Emergent spacetime supersymmetry in an interacting Kitaev chain with explicit supersymmetry_, #link("https://doi.org/10.1103/PhysRevB.111.075136")[Phys. Rev. B *111*, 075136 (2025)].])
#cit(3,[B. Kuprel, #dest("output/pdf/kitaev-bound.pdf")[_Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain_], preprint, 24 December 2026.])
#cit(4,[B. Kuprel, #dest("output/pdf/B28-below.pdf")[_The first zero lies below 0.47 in the supersymmetric Kitaev chain_], 30 December 2026, with the #ext("neighborhood/README.md")[neighborhood theorem].])
#cit(5,[B. Kuprel, #dest("output/pdf/B28-paths.pdf")[_Path counts and the zero set of the supersymmetric Kitaev chain_], 31 December 2026.])

#note[*AI assistance.* OpenAI Codex (GPT-6) assisted with the derivations, formal proofs, verification and writing. The earlier preprint describes the assistance used in that work.]
