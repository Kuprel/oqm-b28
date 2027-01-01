#set document(date: none, title: "Two restoration endpoints from a row of walk counts", author: "Brett Kuprel", keywords: ("B28", "Supersymmetry", "Kitaev chain"))
#let ink = rgb("#142f45")
#let sea = rgb("#005d7d")
#let gray = rgb("#455f72")
#let pale = rgb("#edf5f9")
#let rule = rgb("#b8ccd7")
#let gold = rgb("#955312")
#let sans(x) = text(font: "Lato", x)
#let tag(x) = text(font: "Lato", fill: sea, weight: "bold", size: 9.2pt, tracking: 0.6pt, x)
#let small(x) = text(font: "Lato", size: 10.1pt, fill: gray, x)
#let lead(x) = text(font: "Lato", size: 11pt, fill: sea, weight: "bold", x)
#let key(body) = block(width: 100%, fill: pale, inset: (x: 12pt, y: 10pt), stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)
#let ruleline() = line(length: 100%, stroke: 0.6pt + rule)
#let note(body) = block(width: 100%, above: 10pt, inset: (top: 7pt), stroke: (top: 0.5pt + rule), small(body))
#let sub(t) = block(above: 13pt, below: 8pt, text(font: "Lato", weight: "bold", size: 12pt, fill: sea, t))
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 22mm),
  header: context [
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr) #small[Research note  ·  1 January 2027]
    #v(2pt)
    #ruleline()
  ],
  footer: context [
    #ruleline()
    #v(2pt)
    #small[Brett Kuprel #h(6pt) / #h(6pt) Two restoration endpoints from a row of walk counts]
    #h(1fr)#text(font:"Lato", weight:"bold", fill:sea, size:9.5pt)[#counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 13.8pt, fill: ink, lang: "en")
#set par(leading: 0.806em, spacing: 0.91em, justify: true)
#show heading: it => block(above: 0pt, below: 13pt, text(font: "Lato", size: 18pt, fill: ink, it.body))
#show math.equation.where(block: true): set block(above: 9.5pt, below: 9.5pt)
#show link: set text(fill:sea)
#show raw: set text(size:9.8pt)
#let divisions(cols,..items) = align(center,table(columns: cols, align:left+horizon, stroke:none,
  fill:(x,y)=> if y==0 {rgb("#deedf5")} else if calc.even(y) {rgb("#f4f7f9")},
  inset:(x:7pt,y:5pt),..items))
#let lab(x)=text(size:9.5pt,font:"Lato",weight:"bold",x)
#let home = "https://github.com/Kuprel/oqm-b28"
#let code(file, label) = link(home + "/blob/611c35e06bc86730728cb50babbbfc66cc4fda48/" + file, label)
#let ext(file, label)=code("extensions/" + file + ".lean", label)
#let uc(file, label)=code("extensions/" + file + "/README.md",label)
#let sd(file,label)=ext("saddle/Saddle"+file,label)
#let pd(file,label)=ext("pairdecay/PairDecay"+file,label)
#let bd(file,label)=ext("bandlocal/Band"+file,label)
#let fr(file,label)=ext("fixedfraction/Fraction"+file,label)
#let title(t)=block(above:0pt,below:13pt,text(font:"Lato",weight:"bold",size:22pt,fill:ink,hyphenate:false,t))
#let refnote(body)=note[#tag[LEAN] #h(6pt) #body]
#let od(file,label)=ext("odds/Odds"+file,label)
#let mv(file,label)=ext("varying/Moving"+file,label)
#let tr = math.op("T")
#let H = math.op("H")
#let S = math.op("S")
#let ep = math.op("e")
#let section(number, body)=block(above:0pt,below:13pt,text(font:"Lato",weight:"bold",size:18pt)[#text(fill:sea)[#number]#h(9pt)#body])

#let marks() = {
  set text(font:"Lato",size:9.8pt)
  block(width:100%,height:92pt,above:10pt,below:5pt,{
    let x(i)=5%+i*9%
    place(top+left,dx:x(3),dy:14pt,line(length:36%,stroke:0.9pt+gray))
    place(top+left,dx:x(3),dy:10pt,line(angle:90deg,length:8pt,stroke:0.9pt+gray))
    place(top+left,dx:x(7),dy:10pt,line(angle:90deg,length:8pt,stroke:0.9pt+gray))
    place(top+center,dy:7pt,box(fill:white,inset:(x:7pt,y:1pt))[$R-L$])
    place(top+left,dx:x(0),dy:40pt,line(length:90%,stroke:0.8pt+rule))
    for i in range(11) {
      let high=i in (3,4,6,8,9,10)
      let c=if high {gold}else{sea}
      place(top+left,dx:x(i)-4pt,dy:36pt,circle(radius:4pt,fill:if high {gold}else{white},stroke:1.1pt+c))
      if i in (3,7) {place(top+left,dx:x(i)-4pt,dy:47pt,text(fill:c,weight:"bold",if high {[L]}else{[R]}))}
    }
    place(top+left,dx:x(0),dy:67pt,text(fill:sea)[Open circles  $A_i < B_i$])
    place(top+right,dx:-5%,dy:67pt,text(fill:gold)[Solid circles  $A_i > B_i$])
  })
}

#title[Two restoration endpoints from a row\ of walk counts]
#sans[*Brett Kuprel*] #h(1fr) #small[1 January 2027]
#v(2pt)
#small[Mathematical physics   /   Research note #h(1fr) #link("https://openquantumproblems.com/p/B28")[Open Quantum Problems B28]]
#v(6pt)
#lead[Abstract.] Let $e(alpha)$ be the ground-energy density of the supersymmetric Kitaev chain. Write $p$ for its first zero on $[0,1/2]$ and $p_0$ for the left endpoint of the largest interval ending at $1/2$ on which it vanishes. Whether $p=p_0$ is the remaining single-transition question.

On a cut with $n$ bits consider walks of length $k$. For each number $i$ of marked steps count paths from the empty state and from the $n$ singletons. Let $A_i$ be their sum and let $B_i$ count paths from the empty state with *one more* mark. Inspect $0.09 <= i/k <= 0.16$.

#key[
  #lead[Main theorem.] Take $L$ to be the first inspected index with $A_i >= B_i$, and $R$ the last with $A_i <= B_i$. Then
  $ (2-R/k)/4 -> p, quad (2-L/k)/4 -> p_0, $
  $ (max(R-L,0))/k -> 4(p_0-p). $
  For each tolerance the estimates hold for every sufficiently large $n$ and, at each such $n$, for every sufficiently large $k$.
]
The proof uses a local limit for adjacent coefficients. Their ratio recovers one plus a signed eigenvalue. A change of variable fixes every zero of this eigenvalue, even when a finite cut has multiple roots.

#sub[What remains open]
A sublinear separation along arbitrarily large cuts and arbitrarily long walks at each would settle the question. We prove the equivalence in Lean. The finite calculations in §11 support a stronger inequality. They leave the unbounded case open. The strict bound $p<0.47$ was established separately [4].
#note[Sections 1–3 define the counts and the chain. Sections 4–7 recover the sign and test a prescribed coupling. Sections 8–10 give the limits, the equivalence and an error estimate.]
#pagebreak()
#section(1)[An integer row]

Use $n>=1$ bits numbered $0$ through $n-1$. A set bit is occupied. A flip beyond the string has no effect. Different labels give distinct choices even when the endpoints coincide.

#divisions((1fr,1.05fr,2.5fr),
 [#lab[Move]],[#lab[Multiplicity]],[#lab[Action]],
 [Ordinary],[One],[Stay.],
 [Ordinary],[Four per site],[If site $j$ is occupied, flip $j+1,j+2$. Otherwise stay.],
 [Forward],[Two per site],[If site $j$ is occupied, flip $j,j+1$. Otherwise stay.],
 [Reverse],[Two per edge],[Reverse each site move from the forward rule, retaining loops.])
A forward or reverse move adds one mark. The reverse multiplicity refers to a site move before taking copies. End states are free.

#sub[Which counts to compare]
Let $H_i$ count walks of length $k$ with $i$ marks starting empty. Write $S_i$ for the same count summed over all starts with exactly one occupied site. Put
$ A_i=H_i+S_i, quad B_i=H_(i+1), quad 0<=i<k. $
Inspect indices satisfying $9k<=100i$ and $25i<=4k$. Set
$ L=min {i " inspected" : A_i>=B_i}, quad R=max {i " inspected" : A_i<=B_i}. $
An equality qualifies for both. Each empty set gives the default zero. In the limit both sets are nonempty by §8.

#marks()
#small[Figure 1. A schematic row with several changes of sign. Indices increase from left to right. The two extreme comparisons suffice. A single ordered crossing without a tie would have $R<L$.]

#refnote[#ext("arrow/ArrowCopy")[Edges] · #ext("accum/AccumCount")[Generating polynomials] · #od("Counts")[Counts] · #od("Outside")[Range] · #od("Rows")[Positions]]
#pagebreak()
#section(2)[The signed ground value]

The interacting Kitaev chain [1, 2] has Majorana operators $beta_j,gamma_j$ on a ring of $N>=3$ sites. Each squares to the identity and distinct operators anticommute. With periodic indices, put
$ R_N=sum_j ((1-alpha)beta_j+upright(i)alpha beta_j beta_(j+1) gamma_j), quad H_N=R_N^2/2. $
Write $e(alpha)$ for the thermodynamic limit of the minimum eigenvalue of $H_N$ divided by $N$. This continuous nonnegative function exists on $[0,1/2]$ [3]. For $alpha>0$ change variables to $t=1/alpha-2$ and put $f(t)=e(1/(2+t))$.

#sub[Cutting the chain]
Use $N=n+1$ and let $T_n$ flip the first bit, with $T_0=I$. A cut charge on $n$ bits is the real symmetric matrix given recursively in the two blocks for a new first bit by
$ D_0 (t)=(t-1)I, quad D_(n+1) (t)=mat(D_n (t),t I;t I,-D_n (t)-2T_n). $
Write $C$ for the forward matrix with one copy per site. Let $W_0$ count ordinary moves and $W_1=2(C+C^top)$. Squaring the charge gives the generating matrix
$ W(t)=W_0+t W_1=F_n (t)I-D_n (t)^2, $
$ F_n (t)=1+n(2+t)^2+(t-1)^2=N(2+t)^2-2-6t. $

For $t>0$ this nonnegative walk is primitive. Marked moves can flip any consecutive pair and the last bit, and an ordinary stay is always possible. Its top eigenvalue $lambda_n (t)$ is simple with positive unit eigenvector $u$. Since $D_n$ commutes with $W$, it preserves this line. Define the signed value $s_n$ by
$ D_n u=s_n u, quad lambda_n=F_n-s_n^2. $

#key[
  #lead[Two facts from the cut comparison.] For each fixed $t>0$,
  $ s_n (t)<s_(n+1) (t), quad lim_(n->infinity) (s_n (t)^2)/N=2(2+t)^2 f(t). $
  At positive density the signed values thus diverge to $+infinity$.
]
#refnote[#code("Kitaev/Model.lean")[Chain] · #code("Kitaev/Cut/Cube.lean")[Charge] · #code("Kitaev/Cut/Length.lean")[Size comparison] · #fr("Rate")[Limit] · #od("Derivative")[Eigenvalue]]
#pagebreak()
#section(3)[Where the two endpoints come from]

Let $l_n$ and $b_n$ be the smallest and largest positive roots of $det D_n (t)=0$. A singular charge has ground value zero, so these are also the extreme zeros of $s_n$. Each cut has at least one such zero. The signed value is negative to the left of $l_n$ and positive to the right of $b_n$.

#sub[How roots of a cut locate zeros in the bulk]
The cut results [3, 4] give the following limits and zero test for $0<t<1$.
$ l_n -> l, quad b_n -> b, quad
  f(t)=0 <=> s_n (t)<0 " for every " n. $
For the forward direction, the cut comparison rules out a positive signed value at zero density. Strict increase in $n$ then rules out equality too. For the converse, negative signed values lie above $-1$, so the normalized squares tend to zero.

In particular $f$ vanishes on $[0,l]$ and at $b$. Every $t>b$ has positive density. If $t>l$, choose $m$ with $l_m<t$. At $l_m$ the next cut has a strictly positive signed value. Thus the initial zero interval cannot extend past $l$. In the original coupling,
$ p_0=1/(2+l), quad p=1/(2+b). $

#sub[Choosing an inspection range]
The known zero interval and strict lower bound on $p$ give
$ 0.098<=l<=b<1/0.460135-2. $
Use $q(r)=2r/(2+r)$. At $r=1/alpha-2$ this equals $2-4alpha$. Thus
$ 0.09<q(l)<=q(b)<0.16. $

#key[
  #lead[Direction of the change.] A smaller marked fraction goes with a larger coupling. The first high comparison determines $p_0$ and the last low comparison determines $p$. A positive gap between these endpoints would allow an interval of positive energy between zeros.
]
#refnote[#code("Kitaev/Cut/Transitions.lean")[Largest zero interval] · #ext("synthesis/B28Verified")[Bracket] · #od("Cross")[Zero test] · #od("Ends")[Signs] · #od("Outside")[Positions]]
#pagebreak()
#section(4)[Choosing the coefficient radius]

Fix $n>=1$. Suppress $n$ on $lambda$, $u$ and $s$. For $t>0$ define
$ a(t)=(t lambda'(t))/lambda(t), quad P=W(t)/lambda(t), quad T=(t W_1)/lambda(t), quad X=u u^top. $
Simplicity of $lambda$ gives $lambda'=u^top W_1 u$. Thus $a=u^top T u$ lies strictly between zero and one, since $W_0$ and $W_1$ each have a positive entry.

#sub[A continuous inverse]
The maximum Rayleigh quotient of an affine matrix is convex. Its derivative is nondecreasing. Also $lambda(t)/t$ is strictly decreasing, by comparison on the maximizing vector at the larger radius. Therefore $a$ is strictly increasing.

At zero, $lambda$ stays positive and $lambda'$ is bounded, so $a$ tends to zero. At infinity $lambda$ grows at least linearly and $1-a=u^top W_0 u/lambda$ tends to zero. Hence every $0<x<1$ determines a unique radius $t_n (x)>0$ with $a(t_n (x))=x$. This inverse is continuous.

#sub[A bound for Fourier inversion]
Put $U=W(t exp(upright(i) theta))/lambda(t)=P+(exp(upright(i) theta)-1)T$. Absolute values satisfy $abs(U)<=P$ entrywise. Thus $U$ contracts the norm $max_j abs(v_j)/u_j$ weakly.

At the empty loop, both types of step have positive weight. For $A,B>0$ the loss in squared modulus is
$ (A+B)^2-abs(A+B exp(upright(i) theta))^2=2A B(1-cos theta). $
The loss in modulus is therefore at least $c theta^2$ on $[-pi,pi]$ for some $c>0$. Choose $m$ with $P^(m-1)$ strictly positive. Then $abs(U^m)<=P^(m-1) abs(U)$ distributes this loss to every row. The estimates persist in a neighborhood of a fixed positive radius by continuity and finiteness of the state space.

#key[
  #lead[Uniform damping.] Iterating over blocks of $m$ steps, in any fixed matrix norm we have for some $C,d>0$, locally uniformly in $t$,
  $ norm(U^k)<=C exp(-d k theta^2), quad abs(theta)<=pi. $
]
#refnote[#mv("Range")[Mean] · #mv("Inverse")[Inverse] · #mv("Radius")[Loop] · #mv("Block")[Blocks] · #od("Fourier")[Envelope]]
#pagebreak()
#section(5)[A local limit at two adjacent indices]

Let $k->infinity$ along any sequence with $i/k->x in (0,1)$. Use $t=t_n (i/k)$ for each term, so $a=i/k$ exactly. The radius tends to $t_* = t_n (x)$. For fixed real $y$ set $theta=y/sqrt(k)$, $delta=exp(upright(i) theta)-1$ and $tau=exp(-upright(i) a theta)$.

#sub[The leading term]
All matrices of §4 are evaluated at $t$. The inverse $G=(I-P+X)^(-1)$ exists since the eigenvalues of $P$ off the leading line have absolute value below one. Set
$ Y=G(T X-a X), quad c=u^top T Y u, quad Z=G(T Y-a Y-c X). $
Both arguments of $G$ have columns orthogonal to $u$. Consequently, multiplying out with $X_delta=X+delta Y+delta^2 Z$ yields
$ U X_delta=(1+a delta+c delta^2)X_delta+O(abs(delta)^3). $
All error constants are locally bounded by continuity. Centering changes the scalar to
$ tau(1+a delta+c delta^2)=1-D theta^2+O(abs(theta)^3), quad D=(a(1-a))/2+c>0, $
since $c$ is the quadratic form of $G$ at $(I-X)T u$.

Telescope the one-step error $k$ times. The powers are bounded by §4 and the scalar expansion. The centered scalar raised to $k$ tends to $exp(-D_* y^2)$, with stars denoting evaluation at $t_*$. The accumulated error tends to zero since $k abs(delta)^3->0$. On $I-X$, a fixed large power is small by continuity and the spectral gap at $t_*$. Subsequent powers stay bounded. Thus $(tau U)^k->exp(-D_* y^2)X_*$.

#sub[Free final states]
Let $h$ be the all-ones vector. For $j=0,1$, coefficient extraction at radius $t$ and the substitution $theta=y/sqrt(k)$ give
$ (sqrt(k) t^(i+j))/lambda(t)^k [z^(i+j)] W(z)^k h
  =1/(2pi) integral_(-pi sqrt(k))^(pi sqrt(k)) exp(-upright(i) j theta)(tau U)^k h dif y. $
The extra phase tends to one. By §4 there is an integrable Gaussian majorant independent of $k$. Both vectors tend to the same limit
$ u_* (u_*^top h) dot 1/(2pi) integral_RR exp(-D_* y^2) dif y. $
#refnote[#mv("Correct")[Expansion] · #mv("Powers")[Powers] · #od("Phase")[Centering] · #od("Local")[Local limit]]
#pagebreak()
#section(6)[Recovering the sign]

For any vector $v$ let $H(v)$ be its empty entry and $S(v)$ the sum of its singleton entries. In the empty row of $D_n u=s_n u$, the diagonal entry is $t-1$ and each singleton has weight $t$. Thus
$ (t-1)H(u)+t S(u)=s_n (t) H(u). $

#key[
  #lead[Adjacent quotient.] The common factor in §5 is strictly positive. The change of one power of $t$ between the two indices gives, at fixed $n$,
  $ A_i/B_i -> t_* (H(u_*)+S(u_*))/H(u_*)=1+s_n (t_n (x)) $
  whenever $k -> infinity$ and $i/k -> x in (0,1)$.
]
This is uniform on any compact subinterval of $(0,1)$ if we evaluate the right side at $x=i/k$. Indeed, a sequence violating uniformity would have a subsequence of fractions converging in the subinterval. The displayed limit and continuity would contradict the violation.

#sub[A variable that fixes every zero]
It would be expensive to invert $a$ to test a given coupling. Instead use
$ psi_n (r)=(r F_n' (r))/F_n (r)
  = ((4n-2)r + 2(n+1)r^2)/((4n+2)+(4n-2)r+(n+1)r^2). $
This function is strictly increasing for $r>0$. For example, its derivative with respect to $log r$ is the variance of the exponents with probabilities proportional to the three terms of the denominator. For $0<r<1$ it lies in $(0,1)$.

At a zero $w$ of $s_n$ one has $lambda_n (w)=F_n (w)$ and $lambda_n' (w)=F_n' (w)$, so $a(w)=psi_n (w)$. Since both functions increase strictly, $t_n (psi_n (r))$ and $r$ are on the same side of each zero and agree if either is one. By continuity,
$ "sign" s_n (t_n (psi_n (r))) = "sign" s_n (r). $
No assumption about how many zeros occur or their multiplicity enters this argument.
#refnote[#od("Counts")[Empty row] · #od("Limit")[Quotient] · #od("Uniform")[Uniformity] · #od("Reference")[Variable] · #od("Sign")[Sign]]
#pagebreak()
#section(7)[An integer test at one coupling]

Suppose $r=a/b$ with integers $0<a<b$. For this section only, select one index, without the inspection restriction of §1. Define
$ P=(4n-2)a b+2(n+1)a^2, $
$ Q=(4n+2)b^2+(4n-2)a b+(n+1)a^2, quad i=floor(k P/Q). $
The fraction $P/Q$ is exactly $psi_n (r)$.

#key[
  #lead[Fixed coupling theorem.] The energy density at $alpha=1/(2+r)$ is zero if and only if, for *each* $n>=1$, we have $A_i<B_i$ for every sufficiently large $k$. At positive energy, $A_i>B_i$ for all sufficiently large $n$ and then all sufficiently large $k$.
]

At zero energy $s_n (r)<0$ for every cut by §3. The sign transfer and adjacent quotient of §6 give the required strict inequality. At positive energy $s_n (r)>0$ for all sufficiently large cuts by §2. This yields the opposite strict inequality. In particular, seeing $A_i<=B_i$ at arbitrarily long lengths on each of arbitrarily large cuts would suffice to prove zero energy. The same proof works for every real $0<r<1$ with $i=floor(k psi_n (r))$.

#sub[Example with a small cut]
For $n=1$ the walk is $W(t)=mat(5+4t,2t;2t,5)$. At length four, multiplying $W(t)^4$ by the vector of ones gives the following coefficients.
#divisions((1fr,1fr,1fr,1fr,1fr,1fr),
 [#lab[Index]],[$0$],[$1$],[$2$],[$3$],[$4$],
 [$H_i$],[625],[3,000],[4,200],[2,720],[656],
 [$S_i$],[625],[1,000],[1,800],[1,120],[272])

At $r=1/2$ one gets $P/Q=4/15$ and $i=1$. Here $A_1/B_1=4000/4200=20/21$. Despite this low comparison the bulk energy at $alpha=2/5$ is positive, since $2/5<p$. The cut quantifier is essential.

#refnote[#od("Parameter")[Real test] · #od("Rational")[Rational test] · #od("Limit")[Strict comparisons]]
#pagebreak()
#section(8)[Squeezing the two positions]

Return to the inspected interval $J=[0.09,0.16]$. Put
$ g_n (x)=s_n (t_n (x)), quad L_*=q(l), quad R_*=q(b). $
By §6, uniformly over $i/k in J$ at each fixed $n$, the difference $A_i/B_i-1$ approaches $g_n (i/k)$. We give the two outer exclusions and then produce witnesses on the inner sides. All four statements use the same order of limits.

#sub[Outer exclusions]
The functions $psi_n (r)$ tend to $q(r)$ for $r>0$, also along any sequence of radii tending to $r$. Hence $psi_n (l_n)->L_*$ and $psi_n (b_n)->R_*$. Fix $epsilon>0$.

For every sufficiently large $n$, all of $J$ to the left of or at $L_*-epsilon$ lies strictly below $psi_n (l_n)$. On this closed part $g_n<0$ by §§3 and 6. If nonempty, it has a strictly negative maximum. For all sufficiently large $k$, every inspected index there has $A_i<B_i$. Likewise, to the right of or at $R_*+epsilon$ all inspected indices have $A_i>B_i$.

#sub[Inner witnesses]
Choose $m$ large enough that $l_m<1$ and $q(l_m)$ lies inside $J$ below $L_*+epsilon$. For $n>m$, strict growth with cut size gives
$ s_n (l_m)>s_m (l_m)=0. $
Thus $x_n=psi_n (l_m)$ has $g_n (x_n)>0$ and for large $n$ lies in the same open range. At each such $n$, $i=floor(k x_n)$ gives $A_i>B_i$ there for all sufficiently large $k$.

For the other witness, take $y_n=psi_n (b)$. Since $f(b)=0$, each $s_n (b)<0$. The same argument gives an inspected index with $A_i<B_i$ above $R_*-epsilon$.

#key[
  Both position sets are now nonempty. We have
  $ abs(L/k-L_*)<epsilon, quad abs(R/k-R_*)<epsilon. $
  Applying $x mapsto (2-x)/4$ proves the two endpoint limits on page 1.
]
#refnote[#od("Rates")[Fraction limit] · #od("Outside")[Exclusion] · #od("Inside")[Witnesses] · #od("Readout")[Endpoints]]
#pagebreak()
#section(9)[How much separation would be needed?]

Set $w(n,k)=max(R-L,0)$. Once the two position sets are nonempty, $w$ measures the largest distance from an inspected index with $A_i>=B_i$ to a later one with $A_j<=B_j$, or zero when there is no such pair. Continuity and §8 yield
$ w(n,k)/k -> R_*-L_*=4(p_0-p). $

#key[
  #lead[Single-transition criterion.] We have $p_0=p$ if and only if for every positive integer $m$ the following holds.

  There are arbitrarily large $n$ such that, at each of those $n$, there are arbitrarily large $k$ with $m w(n,k)<k$.
]

Indeed, when the limit is zero the inequality holds for every sufficiently large cut and then every sufficiently large length. A positive limit allows a fixed $m$ with $1/m$ below it. Then the inequality fails throughout the corresponding tail.

#sub[A stronger finite question]
Can one show, at least on the inspected range, that
$ A_(i+1) B_i - A_i B_(i+1)>0 $
for consecutive indices? The ordinary and marked loops at the empty state ensure $B_i>0$ for every $0<=i<k$. The inequality would make $A_i/B_i$ strictly increasing. An earlier ratio at least one could never precede a later ratio at most one. This would force $w=0$ whenever both sets are nonempty.

Expanding gives a question entirely about counts in the same row,
$ H_(i+1)^2-H_i H_(i+2)+S_(i+1) H_(i+1)-S_i H_(i+2)>0. $
Controlling the first two terms alone would leave the singleton contribution unresolved.

#sub[The order of limits]
Checking a single growing sequence of pairs $(n,k)$ need not suffice. The length threshold in §8 may depend on the cut. The equivalence allows a sparse set of successful lengths, provided that set is unbounded at each of unboundedly many cuts.

#refnote[#od("Width")[Normalized separation] · #od("Test")[Equivalence and both tails]]
#pagebreak()
#section(10)[A bound across the inspected range]

Instead of the correction $psi_n$ in §7, use $x=i/k in J$ directly. Put $N=n+1$, $r=2x/(2-x)$, $t=t_n (x)$ and $z=sqrt(2N e((2-x)/4))$.

#key[
  #lead[Simultaneous bound.] For every sufficiently large cut and then every sufficiently large length, at all inspected indices,
  $ z-5<A_i/B_i<4z+13, quad z=0 ==> A_i/B_i<1+3/sqrt(N). $
]

#sub[How far the radius moves]
For large $n$ one has $1/12<t<1/4$ throughout $J$. Indeed, $lambda_n/N$ tends pointwise to a function between $4+4t$ and $(2+t)^2$. The secant slope between $1/12$ and $1/4$ bounds the derivative above at the first point and below at the second. Multiply each bound by the corresponding radius and divide by the value there. In the limit this gives an upper bound below $0.09$ at the first point and a lower bound above $0.16$ at the second.

Set $s=s_n (t)$ and $Gamma=partial_t D_n$. The relation $x lambda_n=t lambda_n'$ gives
$ (2-x)(2+t)N(t-r)=6t+2t s u^top Gamma u-x(2+6t+s^2). $
Since $Gamma^2=N I$ and $s^2<F_n (t)$, we have $abs(u^top Gamma u)<=sqrt(N)$ and $abs(s)<=9sqrt(N)/4$. Substituting in the identity yields
$ sqrt(N) abs(t-r)<=abs(s)/4+1/sqrt(N). $

#sub[Comparing signed values]
The ground singular value $abs(s_n)$ is $sqrt(N)$-Lipschitz by the norm bound on $Gamma$. The cut with one boundary pin removed has positive signed value $v$ at $r$ satisfying
$ abs(z-v/(2+r))<=2, quad abs(v-abs(s_n (r)))<=1. $
Thus $2z-5<=abs(s_n (r))<=3z+7$. Combining with the shift bound and $s>=-1$ gives $z-5<=s<=4z+11$.

If $z=0$, then $s_n (r)<0$. If also $s>0$, a zero between $t$ and $r$ gives $s<=sqrt(N) abs(t-r)<=s/4+1/sqrt(N)$. In either case $s<=4/(3sqrt(N))$. Apply §6 with uniform error less than $1/sqrt(N)$ to finish.
#refnote[#od("Range")[Range] · #od("Shift")[Shift] · #ext("splice/SpliceSignal")[Pin estimate] · #od("Bound")[Bounds] · #od("Uniform")[Quotients]]
#pagebreak()
#section(11)[Evidence and verification]

#sub[Exact finite comparisons]
The #code("extensions/odds/experiment.py")[integer enumeration] checks the strict inequality of §9 over the *whole* row. The maximum length depends on the number of bits. The #code("extensions/odds/records/counts.log")[log] gives these limits and a digest of the counts for each size.

#divisions((1.1fr,1.4fr,1.1fr,1.3fr),
 [#lab[Bits]],[#lab[Comparisons]],[#lab[Strict]],[#lab[Failures]],
 [1 through 22],[147,837],[147,837],[0])

At 22 bits, lengths two through 16 give 120 comparisons. A #code("extensions/odds/compare.py")[second implementation] propagates each start distribution forward, storing each coefficient separately. The #code("extensions/odds/records/compare.log")[results] agree through six bits at all the recorded lengths, and for seven through ten bits at lengths up to 28. This evidence does not establish the arbitrary-size criterion.

#sub[Lean verification]
The #link(home + "/tree/611c35e06bc86730728cb50babbbfc66cc4fda48")[source snapshot] includes the proofs and records. Follow the #uc("synthesis")[build guide] through the zero interval at $t=0.098$. From the repository root run

#block(fill:pale,inset:9pt,width:100%)[```sh
nice -n 10 lake env python3 -B extensions/odds/check.py
```]
The #od("Audit")[theorem audit] covers 95 statements. Independent #code("extensions/odds/records/replay.log")[kernel replay] checked 1,979 declarations across 236 modules. The results include the adjacent quotient, the test at one coupling, both endpoint limits, the equivalence and the simultaneous bound. The proofs use no output of the enumeration.

#sub[References]
#small[
  [1] U. Miura, K. Shimomura and K. Totsuka. Interacting Kitaev chain with $cal(N)=1$ supersymmetry. #link("https://doi.org/10.1103/PhysRevB.109.085141")[Physical Review B 109, 085141 (2024)].#parbreak()
  [2] U. Miura and K. Totsuka. Emergent spacetime supersymmetry in an interacting Kitaev chain with explicit supersymmetry. #link("https://doi.org/10.1103/PhysRevB.111.075136")[Physical Review B 111, 075136 (2025)].#parbreak()
  [3] B. Kuprel. #code("output/pdf/kitaev-bound.pdf")[Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain]. Preprint, December 2026.#parbreak()
  [4] B. Kuprel. #code("output/pdf/B28-strict-bracket.pdf")[Strict bounds on the first zero in the supersymmetric Kitaev chain]. Research note, 31 December 2026.
]
#note[Authorship and AI use. Brett Kuprel directed the project. OpenAI Codex (GPT-6) assisted with the proofs, computations, verification, Lean formalization and writing. This research note has not been peer reviewed.]
