#set document(date: none, title: "Path counts and the zero set of the supersymmetric Kitaev chain", author: "Brett Kuprel", keywords: ("B28", "Supersymmetry", "Kitaev chain"))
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
    #small[Brett Kuprel #h(6pt) / #h(6pt) Path counts and the zero set]
    #h(1fr)#text(font:"Lato", weight:"bold", fill:sea, size:9.5pt)[#counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 13.0pt, fill: ink, lang: "en")
#set par(leading: 0.8em, spacing: 1.01em, justify: true)
#show heading: it => block(above: 0pt, below: 13pt, text(font: "Lato", size: 18pt, fill: ink, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#show link: set text(fill:sea)
#show raw: set text(size:9.6pt)
#let divisions(cols,..items) = align(center,table(columns: cols, align:left+horizon, stroke:none,
  fill:(x,y)=> if y==0 {rgb("#dcefeb")} else if calc.even(y) {rgb("#f2f6f8")},
  inset:(x:7pt,y:5pt),..items))
#let lab(x)=text(size:9.5pt,font:"Lato",weight:"bold",x)

#block(above:0pt,below:15pt,text(font:"Lato",weight:"bold",size:23.4pt,fill:ink,hyphenate:false)[Path counts and the zero set of the\ supersymmetric Kitaev chain])
#sans[*Brett Kuprel*] #h(1fr) #small[Stanford University]
#v(1pt)
#small[Companion to the 24 December 2026 preprint #h(1fr) #link("https://openquantumproblems.com/p/B28")[Problem B28]]
#v(6pt)
#lead[Abstract.] We give an integer criterion for a single supersymmetry-restoration transition. On each finite ring, count paths by the number of marked moves. A rule selects some of these integers. Their last index locates the first zero of the infinite-volume energy density in the limit. Their largest spacing measures the widest interval of positive density between zeros. Both limits exist regardless of how many transitions occur.

#sub[Two numbers from each ring]
Write $e(alpha)$ for the limiting ground energy per site at coupling $0<=alpha<=1/2$. Set $p=min{alpha:e(alpha)=0}$. For each $N>=3$ count the paths of §1 with $k=N^2$ steps and exactly $j$ marks. Call this count $c_j$ and set $D=2k$. Select the indices $0<=j<=k$ satisfying
$ 8^N c_j j^j (D-j)^(D-j) >= N^k D^D. $
Use $0^0=1$. Zero is always selected. Let $J_N$ be the last selected index and $G_N$ the largest difference between consecutive selected indices, or zero for a singleton.
#key[
  #lead[Theorem 1.] Let $Delta$ be the maximum length of an open interval on which $e>0$ and whose endpoints are zeros of $e$. Set $Delta=0$ if no such interval exists. Then
  $ p=lim_(N->infinity) (1/2-J_N/(4N^2)), quad Delta=lim_(N->infinity) G_N/(4N^2). $
  In particular, the zero set equals $[p,1/2]$ if and only if $G_N=o(N^2)$.
]

#sub[The remaining question]
The finite test involves only a count and an integer comparison at each index. All the selected indices form one consecutive block through 18 sites. The question is whether the largest spacing divided by $N^2$ tends to zero. The proof permits missing indices, even an unbounded number of them.

Previous work [3, 4] gives $0.460135<p<50000/106383<0.47$. This settles the numerical target in the catalogue. It leaves open whether positive density can return between $p$ and $1/2$. The second limit addresses exactly that question.

#note[*Verification.* Lean checks the general criterion independently of the finite tables. Sections 7 and 8 give the calculations, proof links and verification commands.]
#pagebreak()
= 1   Counting paths on the physical ring

Use periodic Majorana operators $beta_i,gamma_i$, self-adjoint with anticommutators $2delta_(i j)$ within each family and zero between families. In the convention of [1–3],
$ R_N &= sum_(i=0)^(N-1) ((1-alpha)beta_i + "i" alpha beta_i beta_(i+1) gamma_i), quad beta_N=beta_0, \
 H_N &=1/2 R_N^2, quad E_N(alpha)=min "spec" H_N, quad e(alpha)=lim_(N->infinity) E_N(alpha)/N. $
The last limit is uniform. The continuous nonnegative function $e$ satisfies $e(0)=1/2$ and $e(1/2)=0$.

#sub[The rules]
A configuration assigns an occupation of zero or one to each site, with an odd total. Start at any such configuration. Each step chooses a site $i$. A *flip* toggles the two occupations at $i+1$ and $i+2$, with indices taken modulo $N$. It preserves parity.
#divisions((1fr,1fr,2.2fr),
 [#lab[Site $i$]], [#lab[Ordinary]], [#lab[Marked]],
 [Occupied], [Flip], [Flip],
 [Empty], [Stay], [Flip, or stay in either of two ways])
A site choice and a mark are part of the path. At an empty site the two marked stays have different labels. Count all allowed choices with no constraint on the final state.

#let ring(full) = box(width:120pt,height:111pt)[
  #place(top+left,dx:20pt,dy:15pt,circle(radius:40pt,stroke:1pt+rule))
  #for j in range(7) {
    let a = (j+0.5)*360deg/7
    let x = calc.sin(a)
    let y = -calc.cos(a)
    let col = if j < 2 {gold} else if j == 6 {sea} else {ink}
    let rad = if j == 6 {6pt} else {5pt}
    place(top+left,dx:60pt+40pt*x - rad,dy:55pt+40pt*y - rad,circle(radius:rad,stroke:1.45pt+col,fill:if j in full {col} else {white}))
    place(top+left,dx:54pt+52pt*x,dy:51pt+52pt*y,box(width:12pt,align(center,text(font:"Lato",size:9pt,fill:col,weight:"bold")[#j])))
  }
]
#align(center,grid(columns:(120pt,85pt,120pt),align:center+horizon,
 ring((1,4,6)), [#lead[$i=6$] \ #text(size:20pt,fill:sea)[$arrow.r.long$]], ring((0,4,6))))
#align(center,small[The occupied site #text(fill:sea,weight:"bold")[6] triggers a flip of #text(fill:gold,weight:"bold")[0 and 1]. Filled circles denote occupations.])

#sub[The first two counts]
For length $k$ there are $2^(N-1) N^k$ ordinary paths. Under a uniformly chosen initial state, each fixed sequence of ordinary moves preserves the uniform law, since each move is an involution. A marked step gives one or three choices with equal probability. Choosing its position therefore gives
$ c_0=2^(N-1)N^k, quad c_1=2k c_0. $
These equalities provide simple checks on the integer calculation.
#pagebreak()
= 2   The ground energy in a path sum

For now $k$ can be any positive length. Put $P_k(s)=sum_(j=0)^k c_j s^j$. Give each ordinary choice weight 1 and each marked choice weight $s$. Write $x^i$ for the configuration after flipping the two sites following $i$. If $z_i=+1$ for occupied and $-1$ for empty, the matrix $K$ of one step acts by
$ (K u)(x) = sum_i (a(z_i) u(x) + b(z_i) u(x^i)). $
#divisions((1fr,1.7fr,1.7fr),
 [#lab[Occupation]], [#lab[Stay weight $a$]], [#lab[Flip weight $b$]],
 [$z=+1$], [$0$], [$1+s$],
 [$z=-1$], [$1+2s$], [$s$])
The matrix is symmetric because $x mapsto x^i$ is an involution preserving $z_i$. Summing over the first step proves $P_k(s)=sum_(x,y)(K^k)_(x y)$.

#sub[The choice of parameter]
Fix $0<alpha<1/2$ and set $s=(1-2alpha)/(2alpha)$. The periodic row formula linked in §8 gives a positive vector $u$ on the odd configurations satisfying
$ E_N u(x)=sum_i (d(z_i)u(x)-r(z_i)u(x^i)), $
$ d(z)=frac((1-alpha)^2+alpha^2,2)+alpha(1-alpha)z, quad r(z)=alpha(1-alpha+alpha z). $
Indeed the finite ground energy is positive in the interior. The charge interchanges parities isomorphically on the ground space. In the odd sector a change of signs makes every off-diagonal entry nonpositive. The pair flips connect that sector, so one may take the absolute amplitudes of a ground vector with nonzero odd part.
#key[
  #lead[Lemma 2.] Write $rho=1-2E_N/N$. Then $0<=rho<=1$ and
  $ K u=N(1+s)^2 rho u. $
]
To see the identity, substitute $2alpha^2 a(z)=1/2-d(z)$ and $2alpha^2 b(z)=r(z)$ into the row equation. Now use $2alpha(1+s)=1$. Positivity of $u$ and nonnegativity of $K$ give $rho>=0$, while $E_N>=0$ gives $rho<=1$.

#lead[Three sites.]
A configuration is either a singleton or fully occupied. On functions constant on the singleton orbit, the step matrix is
$ mat(2+6s, 1+s; 3(1+s),0). $
The first row starts at a singleton. A flip from the occupied site leads to the full state. The unequal orbit sizes explain the asymmetric entries.

#note[For $alpha=1/2$ we have $s=0$. Every row sums to $N$, giving $P_k(0)=2^(N-1)N^k$.]
#pagebreak()
= 3   One inequality per ring

For $0<alpha<1/2$ normalize the polynomial by
$ Z_k(alpha)=P_k(s)/(N^k (1+s)^(2k)). $
Lemma 2 gives a uniform comparison with the finite energy.
#key[
  #lead[Lemma 3.] For every positive $k$,
  $ rho^k <= Z_k(alpha) <= 2^N rho^k. $
]
*Proof.* Set $M=K^k$ and $lambda=N(1+s)^2 rho$. At a largest coordinate of $u$, the equation $M u=lambda^k u$ shows that the corresponding row sum is at least $lambda^k$. All entries are nonnegative. For the other direction, symmetry and the arithmetic–geometric mean inequality give
$ 2M_(x y)<=M_(x y) u_y/u_x + M_(y x) u_x/u_y. $
Summing these terms gives $P_k(s)<=2^(N-1)lambda^k$, a slightly sharper upper estimate than stated.

#sub[From a total energy to a density]
From here on $k=N^2$. We use two finite-size bounds proved in the companion project,
$ |E_N-N e(alpha)|<=sqrt(2) alpha < 3/4, quad
   e(alpha)=0 arrow.r.double E_N <= alpha^2. $
The second follows from the surface estimate in §8. In particular at a zero, Bernoulli's inequality gives $rho^N >= 1-2E_N >=1/2$ and hence $Z_k >= 2^(-N)$. This last conclusion holds also at $alpha=1/2$ by counting ordinary paths.
#key[
  #lead[Proposition 4.] At $0<alpha<1/2$, the density is zero if and only if
  $ 8^N P_k(s)>=N^k (1+s)^(2k) $
  for every $N>=3$. Requiring the inequality at arbitrarily large sizes is equivalent.
]
*Proof.* The lower bound at a zero implies the inequality. Conversely, whenever it holds,
$ 8^(-N) <= Z_k(alpha) <= 2^N rho^(N^2), quad
 1/16 <= rho^N <= exp(-2E_N). $
Since $16<exp(3)$, we obtain $E_N<3/2$ and $N e(alpha)<9/4$. Along any unbounded sequence of such sizes the density must vanish.

#note[Thus one failed inequality proves positive density at the coupling tested. An individual pass only gives an upper bound on the density.]
#pagebreak()
= 4   Locating zeros with individual terms

Let $q=1-2alpha$. The substitution $s=q/(1-q)$ writes $Z_k$ as a sum of nonnegative terms. Define the center $a_j$ of each term by
$ m_j(alpha)=frac(c_j,N^k) q^j (1-q)^(D-j), quad
  a_j = (1-j/D)/2 = 1/2-j/(4k). $
The selection rule of Theorem 1 means exactly $m_j(a_j)>=8^(-N)$. Write $S_N$ for the set of selected centers. These lie in $[1/4,1/2]$.

#sub[How quickly a term decreases]
For $u=j/D$ consider $f(q)=q^j (1-q)^(D-j) exp(2D(q-u)^2)$. Differentiating in $0<q<1$ gives
$ q(1-q) f'(q) &= f(q) (j-D q + 4D q(1-q)(q-u)) \
                &= f(q) D (u-q) (1-2q)^2. $
The maximum on $[0,1]$ occurs at $q=u$, including the case $j=0$ by continuity. Substitution gives
$ m_j(alpha) exp(16N^2 |alpha-a_j|^2) <= m_j(a_j). $
#align(center, box(width:410pt, height:90pt)[
  #let a = 7/18
  #let xx(t) = 22pt + (t - 0.25)*960pt
  #let yy(v) = 69pt - 60pt*v
  #let point(t,v) = (xx(t), yy(v))
  #for (val, lab) in ((0, "0"), (.5,"½"),(1,"1")) {
    place(top+left,line(start:point(0.25,val),end:point(0.5,val),stroke:0.5pt+rule))
    place(top+left, dx:5pt, dy:yy(val)-5pt, small(lab))
  }
  #place(top+left,line(start: point(a,0),end: point(a,1),stroke:(thickness:0.7pt,paint:gray,dash:"dotted")))
  #for t in (0.25,0.3,0.35,0.4,0.45,0.5) {
    place(top+left, dx:xx(t)-14pt, dy:73pt,box(width:28pt,align(center,small(str(t)))))
  }
  #let peak(t)=calc.pow((1 - 2*t)/(1 - 2*a),4)*calc.pow(t/a,14)
  #let envelope(t)=calc.exp(-144*calc.pow(t - a,2))
  #for (curve,colour) in ((envelope,gold),(peak,sea)) {
    for i in range(120) {
      let t = 0.25+i/480
      let u = 0.25+(i+1)/480
      place(top+left,line(start:point(t,curve(t)),end:point(u,curve(u)),stroke:(thickness:1.4pt,paint:colour,cap:"round")))
    }
  }
  #place(top+left,dx:280pt,dy:10pt,box(width:130pt)[#set par(justify:false)
    #small[*Example* #h(1em) $N=3$, $j=4$\
    #text(fill:sea,weight:"bold")[Term divided by its peak]\
    #text(fill:gold,weight:"bold")[Exponential upper bound]\
    Center at $alpha=7/18$.]
  ])
])
#key[
  #lead[Lemma 5.] The following estimates hold for every $N>=3$.
  + If $e(alpha)=0$, then some $a_j in S_N$ satisfies $16N|alpha-a_j|^2<3$.
  + If $a_j in S_N$, then $N e(a_j)<9/4$.
]
*Proof.* At a zero, the sum of the $k+1$ terms is at least $2^(-N)$. Since $N^2+1<=4^N$, some term reaches $8^(-N)$. Its value at the center is at least as large, which proves selection. Every term at its center is at most $2^N$ by Lemma 3 and the endpoint count. The exponential factor above is thus at most $16^N<exp(3N)$, giving the asserted distance.

Conversely, a selected term suffices to pass Proposition 4 at its center. The proof of that proposition gives the density bound there. At the right endpoint the bound follows from $e(1/2)=0$.

#note[The first estimate controls distance. The second controls energy. Converting the latter to distance from the zero set uses compactness and yields no explicit rate here.]
#pagebreak()
= 5   Proof of the two limits

Let $S={alpha in [0,1/2]:e(alpha)=0}$. It is compact and contains $1/2$. We first show that for every $epsilon>0$, at all sufficiently large $N$,
#key[
  Every point of $S$ lies within $epsilon$ of $S_N$, and every point of $S_N$ lies within $epsilon$ of $S$.
]
The first assertion follows uniformly from Lemma 5. For the second, remove all open $epsilon$-neighborhoods of zeros from $[0,1/2]$. If the remaining compact set is nonempty, the minimum of $e$ on it is positive. Once $9/(4N)$ is smaller than this minimum, Lemma 5 excludes all selected centers from that set.

#sub[The first zero]
It follows that the smallest points of $S_N$ and $S$ differ by at most $epsilon$. Since the center decreases with the index,
$ min S_N=1/2-J_N/(4N^2) arrow.r.long p. $
The estimate in the first direction alone gives $p>min S_N-sqrt(3/(16N))$ at every size.

#sub[The widest gap]
For a nonempty compact $A subset.eq [0,1/2]$ call $(a,b)$ a gap if $a,b in A$, $a<=b$ and $A ∩ (a,b)=∅$. Degenerate gaps are allowed. The set of endpoint pairs is compact. Indeed, within $A times A$ impose $a<=b$ and, for each $x in A$, the closed condition $x<=a$ or $b<=x$. Thus a largest gap length $w(A)$ exists.

Suppose $A,B$ approximate one another within $epsilon$ as in the box. For any gap in $A$ of length greater than $2epsilon$, the open interval $(a+epsilon,b-epsilon)$ is disjoint from $B$. Points of $B$ lie near both endpoints. Take the largest point of $B$ at or below $a+epsilon$ and the smallest at or above $b-epsilon$. They bound a gap in $B$ of length at least $b-a-2epsilon$. Shorter gaps already satisfy $b-a<=2epsilon$. By symmetry,
$ |w(A)-w(B)|<=2epsilon. $
#align(center,box(width:392pt,height:68pt)[
  #for (y,c,lab,lst) in ((14pt,sea,"A",(0,22,51,85,236,268,311)),(40pt,gold,"B",(4,36,55,96,224,250,273,318))) {
    place(top+left,dx:4pt,dy:y - 6pt,text(font:"Lato",size:10pt,fill:c,weight:"bold")[#lab])
    place(top+left,dx:29pt,dy:y,line(length:340pt,stroke:0.65pt+rule))
    for k in lst {
      place(top+left,dx:36pt+k*1pt,dy:y - 3pt,circle(radius:3pt,fill:c))
    }
  }
  #for z in (124pt,275pt) {
    place(top+left,dx:z - 15pt,dy:3pt,rect(width:30pt,height:48pt,fill:rgb("#6380981c")))
  }
  #place(top+left,dx:126pt,dy:50pt,box(width:146pt,align(center,small[At least $b-a-2epsilon$])))
  #place(top+left,dx:121pt,dy: -1pt,small[$a$])
  #place(top+left,dx:273pt,dy: -1pt,small[$b$])
  #place(top+left,dx:139pt,dy:40pt,line(length:121pt,stroke:2pt+gold))
  #place(top+left,dx:126pt,dy:14pt,line(length:147pt,stroke:2pt+sea))
])
Consequently $G_N/(4N^2)=w(S_N) arrow.r.long w(S)=Delta$. The last equality holds because the density is strictly positive between successive zeros. Any point of $[p,1/2]$ outside $S$ lies between two such zeros, so $Delta=0$ is equivalent to a single interval of zeros.

#note[*Subsequences.* For every positive integer $d$, it suffices to find arbitrarily large $N$ with $d G_N<4N^2$. The sizes may depend on $d$. The limit then forces $Delta=0$.]
#pagebreak()
= 6   Two stronger tests

The criterion in Theorem 1 only concerns a spacing. Two other conditions on the same counts would also give a single transition. Each asks for a finite family of inequalities at arbitrarily large sizes.

#sub[One sign change]
In the variable $s$, the threshold of Proposition 4 is the sign of
$ Q_N(s)=8^N P_k(s)-N^k(1+s)^(2k). $
The constant term is positive. The coefficients above degree $k$ are negative. Suppose that for some $0<=r<=k$,
$ 8^N c_j &>= N^k binom(2k,j) && (0<=j<r), \
   8^N c_j &<= N^k binom(2k,j) && (r<j<=k). $
There is no condition at $r$. For $s>0$, every term in $Q_N(s)/s^r$ is nonincreasing. The parameter $s$ decreases as $alpha$ increases. Thus if the test passes at $p<1/2$, it passes for all $p<alpha<1/2$. At arbitrarily large sizes this suffices by Proposition 4. The case $p=1/2$ is immediate.

#sub[Adjacent coefficients]
A stronger hypothesis at a given size is
#key[
$ (j+1)c_(j+1) <= (2k-j)c_j quad (0<=j<k). $
]
Under this hypothesis $c_j/binom(2k,j)$ is nonincreasing in $j$, so the split above exists. Moreover $2k P_k(s)-(1+s)P_k'(s)$ has nonnegative coefficients. Consequently $Z_k(alpha)$ increases weakly with $alpha$.

#lead[Proposition 6.] If the adjacent inequalities hold at arbitrarily large sizes, then $e$ is nonincreasing on $[0,1/2]$.

*Proof.* For $0<alpha<beta<1/2$, Lemma 3 gives $rho(alpha)^k<=2^N rho(beta)^k$. Taking $k$-th roots and using $2^(1/N)<=1+1/N$ by Bernoulli's inequality gives
$ rho(alpha) <= rho(beta)+1/N, quad E_N(beta) <= E_N(alpha)+1/2. $
Divide by $N$ and pass to the limit along the stated sizes. Continuity supplies the endpoints.

#note[Monotonicity would give a stronger statement than the interval property. Neither of the two coefficient conditions has been proved for unbounded ring sizes.]
#pagebreak()
= 7   Finite calculations

For each starting configuration $x$, store a polynomial $v_x$ initialized to 1. To add a step, replace it by $sum_i (a(z_i)v_x + b(z_i)v_(x^i))$ using the previous layer and the weights of §2. Induction on the length shows that the coefficient at $j$ counts paths from $x$ with $j$ marks. Configurations in the same rotation orbit have equal polynomials. We store just one representative per orbit and weight the final sum by orbit lengths.

#sub[What the integers say]
Here $r$ denotes the last index with a strictly positive coefficient in $Q_N$. Both $r$ and $J_N$ involve a comparison to $8^(-N)$, with different normalizations. They can differ even on small rings.

#divisions((0.75fr,1.05fr,1.15fr,1fr,1fr,1fr,1.35fr),
 [#lab[Sites $N$]], [#lab[Steps $k$]], [#lab[Orbits]], [#lab[Split $r$]], [#lab[$J_N$]], [#lab[$G_N$]], [#lab[$min S_N$]],
 [3], [9], [2], [9], [9], [1], [0.2500],
 [5], [25], [4], [25], [24], [1], [0.2600],
 [7], [49], [10], [46], [44], [1], [0.2755],
 [9], [81], [30], [71], [69], [1], [0.2870],
 [12], [144], [172], [118], [115], [1], [0.3003],
 [15], [225], [1,096], [174], [170], [1], [0.3111],
 [17], [289], [3,856], [217], [212], [1], [0.3166],
 [18], [324], [7,286], [239], [235], [1], [0.3187],
)
#v(4pt)
#small[Selected rows from the complete calculation for $3<=N<=18$. Only the last column is rounded.]

#sub[Interpretation]
On the 18-site ring the selected indices run from 0 through 235 with no omissions. The last center in this order is $1/2-235/1296$. It is far from the rigorous enclosure of $p$ on page 1. At this size the bound $e(a_j)<9/(4N)$ still permits a density close to $1/8$. Estimating $p$ by extrapolating this table would require information about convergence.

#sub[Checking the arithmetic]
The supplied table contains all the coefficients at length $N^2$. The script checks $c_0$ and $c_1$, selects the indices using integers, computes consecutive differences and tests the two criteria of §6. For each of the 16 sizes, the adjacent comparison is an equality at zero and strict at every other index below $k$.

#note[*Three-site check.* Multiply the matrix of §2 nine times between the row $(3,1)$ and the column $(1,1)^"T"$. The constant term is $78 732$ and the coefficient of $s^9$ is $73 539 576$.]
#pagebreak()
= 8   Proof guide and references

#let tree = "https://github.com/Kuprel/oqm-b28/blob/d64c1331ee5e1ab4615329e9f6cb375085978cde/"
#let dest(path, body) = link(tree+path,body)
#let ext(path, body) = dest("extensions/"+path,body)
#let walk(path, body) = ext("survival/Survival"+path+".lean",body)
#let gap(path, body) = ext("pathgap/PathGap"+path+".lean",body)
The formalization uses $n=N-3$ so that all natural numbers index admissible rings. The Lean representation assigns bit zero to an occupied site. The integer program uses a set bit for the same occupation.

#divisions((1fr,1.75fr),
 [#lab[Statement]], [#lab[Lean sources]],
 [Periodic chain], [#dest("Kitaev/PeriodicRows.lean")[Sign convention] and #dest("Kitaev/PeriodicDoublet.lean")[ground doublet]],
 [Energy estimates], [#dest("Kitaev/SpinEstimate.lean")[Finite-size error] and #ext("surface/SurfaceRing.lean")[surface bound]],
 [Walk and Lemma 2], [#walk("Walk")[Move weights], #walk("Count")[integer counts] and #walk("State")[eigenvector]],
 [Lemma 3 and Proposition 4], [#walk("Mass")[Row comparison] and #walk("Threshold")[polynomial criterion]],
 [Lemma 5], [#gap("Peak")[Peak bound], #gap("Score")[selection] and #gap("Energy")[energy]],
 [First limit of Theorem 1], [#gap("Edge")[Largest index and first zero]],
 [Second limit of Theorem 1], [#gap("Scope")[Two covers], #gap("Width")[gap stability], #gap("Discrete")[finite gaps], #gap("Signal")[limit] and #gap("Maximum")[attainment]],
 [Single transition], [#gap("Limit")[Arbitrarily large sizes] and #walk("Crossing")[one sign change]],
 [Proposition 6], [#walk("Order")[Coefficient comparison] and #walk("Limit")[monotonicity]]
)
#sub[Reproduction]
With the project built in Lean 4.38.0-rc2, run both checks from the repository root.
#block(fill:rgb("#f2f6f8"),inset:7pt,width:100%)[
#raw("nice -n 10 lake env python3 -B extensions/survival/check.py")\
#raw("nice -n 10 lake env python3 -B extensions/pathgap/check.py")
]
#small[The #ext("survival/README.md")[walk guide] and #ext("pathgap/README.md")[gap guide] give the #ext("pathgap/records/replay.log")[replay record], #ext("pathgap/PathGapAudit.lean")[axiom audit], #ext("pathgap/records/counts.txt")[integer table] and #ext("pathgap/selected.py")[selection script]. Regenerating the table uses #ext("survival/tally.cpp")[C++17 and GMP]. The finite calculations are separate from the Lean proofs.]

#sub[References]
#set text(size:11.55pt)
#set par(leading:0.62em,spacing:0.82em)
#let cit(i,z) = grid(columns:(22pt,1fr),inset:0pt, [#lead[#i.]], z)
#cit(1,[U. Miura, K. Shimomura and K. Totsuka, _Interacting Kitaev chain with $cal(N)=1$ supersymmetry_, #link("https://doi.org/10.1103/PhysRevB.109.085141")[Phys. Rev. B *109*, 085141 (2024)].])
#cit(2,[U. Miura and K. Totsuka, _Emergent spacetime supersymmetry in an interacting Kitaev chain with explicit supersymmetry_, #link("https://doi.org/10.1103/PhysRevB.111.075136")[Phys. Rev. B *111*, 075136 (2025)].])
#cit(3,[B. Kuprel, #dest("output/pdf/kitaev-bound.pdf")[_Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain_], preprint, 24 December 2026.])
#cit(4,[B. Kuprel, #dest("output/pdf/B28-below.pdf")[_The first zero lies below 0.47 in the supersymmetric Kitaev chain_], 30 December 2026, with the #ext("neighborhood/README.md")[neighborhood theorem].])

#note[*AI assistance.* OpenAI Codex (GPT-6) assisted with the derivations, formal proofs, verification and writing. The earlier preprint describes the assistance used in that work.]
