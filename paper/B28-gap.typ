#set document(date: none, title: "Intervals of marked walks in the supersymmetric Kitaev chain", author: "Brett Kuprel", keywords: ("B28", "Supersymmetry", "Kitaev chain"))
#let ink = rgb("#142f45")
#let sea = rgb("#006a63")
#let gray = rgb("#455f72")
#let pale = rgb("#edf6f4")
#let rule = rgb("#b5cfcd")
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
    #small[Brett Kuprel #h(6pt) / #h(6pt) Marked walks in the supersymmetric Kitaev chain]
    #h(1fr)#text(font:"Lato", weight:"bold", fill:sea, size:9.5pt)[#counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 13.8pt, fill: ink, lang: "en")
#set par(leading: 0.806em, spacing: 0.91em, justify: true)
#show heading: it => block(above: 0pt, below: 13pt, text(font: "Lato", size: 18pt, fill: ink, it.body))
#show math.equation.where(block: true): set block(above: 9.5pt, below: 9.5pt)
#show link: set text(fill:sea)
#show raw: set text(size:9.8pt)
#let divisions(cols,..items) = align(center,table(columns: cols, align:left+horizon, stroke:none,
  fill:(x,y)=> if y==0 {rgb("#dcefeb")} else if calc.even(y) {rgb("#f2f6f8")},
  inset:(x:7pt,y:5pt),..items))
#let lab(x)=text(size:9.5pt,font:"Lato",weight:"bold",x)
#let home = "https://github.com/Kuprel/oqm-b28"
#let code(file, label) = link(home + "/blob/ea2b337f3fd82b1a510d43830b7ffb6471e57515/" + file, label)
#let ext(file, label)=code("extensions/" + file + ".lean", label)
#let uc(file, label)=code("extensions/" + file + "/README.md",label)
#let sd(file,label)=ext("saddle/Saddle"+file,label)
#let pd(file,label)=ext("pairdecay/PairDecay"+file,label)
#let bd(file,label)=ext("bandlocal/Band"+file,label)
#let fr(file,label)=ext("fixedfraction/Fraction"+file,label)
#let title(t)=block(above:0pt,below:13pt,text(font:"Lato",weight:"bold",size:22pt,fill:ink,hyphenate:false,t))
#let refnote(body)=note[#tag[LEAN] #h(6pt) #body]
#let cells() = {
  set text(font:"Lato",size:9.5pt)
  block(width:100%, height:92pt, above:9pt, below:4pt, {
    let x(i) = 4%+i*11.5%
    place(top+left,dx:x(2.27),dy:2pt,rect(width:39.1%,height:57pt,fill:pale))
    place(top+left,dx:x(2.27),dy:2pt,rect(width:39.1%,height:2pt,fill:sea))
    place(top+left,dx:x(2.57),dy:9pt,text(fill:sea,weight:"bold")[Interval of failing fractions])
    place(top+left,dx:x(0),dy:38pt,line(length:92%,stroke:.9pt+gray))
    for i in range(9) {
      place(top+left,dx:x(i),dy:31pt,line(angle:90deg,length:14pt,stroke:.8pt+gray))
      if i in (0,1,2,6,7,8) {
        place(top+left,dx:x(i)-2.8pt,dy:35.2pt,circle(radius:2.8pt,fill:ink))
      } else {
        place(top+left,dx:x(i)-3.5pt,dy:34.5pt,circle(radius:3.5pt,fill:white,stroke:1.1pt+gold))
      }
    }
    place(top+left,dx:x(3),dy:53pt,line(length:11.5%,stroke:2pt+gold))
    place(top+left,dx:x(3)-3.5pt,dy:59pt,text(fill:gold)[$s$])
    place(top+left,dx:x(4)-11pt,dy:59pt,text(fill:gold)[$s+1$])
    place(top+left,dx:x(0),dy:63pt,text(fill:gray)[Grid of fractions])
    place(top+right,dx:-4%,dy:63pt,text(fill:gray)[Gold bar marks a full cell inside])
  })
}
#let tr = math.op("T")
#let H = math.op("H")
#let S = math.op("S")
#let ep = math.op("e")
#let section(number, body)=block(above:0pt,below:13pt,text(font:"Lato",weight:"bold",size:18pt)[#text(fill:sea)[#number]#h(9pt)#body])

#title[Intervals of marked walks in the\ supersymmetric Kitaev chain]
#sans[*Brett Kuprel*] #h(1fr) #small[1 January 2027]
#v(2pt)
#small[Mathematical physics   /   Research note #h(1fr) #link("https://openquantumproblems.com/p/B28")[Open Quantum Problems B28]]
#v(5pt)
#lead[Abstract.] Does the ground-energy density of the interacting Kitaev chain stay zero after it first vanishes? A return to positive energy would force an interval of atypical behavior in pairs of finite walks. One walk starts empty, the other at a single occupied bit. We condition on the fraction of marked steps and compare how often the two walks use the forward orientation of a mark.

#key[
  #lead[Two consequences of a return.] Fix any integer $m>=0$. At each sufficiently large cut with $n$ free bits, an open interval of fractions would force the empty walk to have more than $m floor(log_2 (n+1))$ extra forward marks on average, at *every length* realizing a fraction in the interval.

  With a constant allowance $m$, a *common interval* works across all sufficiently large cuts. At each fixed fraction in this interval, the strict inequality holds for all sufficiently large lengths, allowing rounding to a neighboring mark count.
]

Both conclusions hold inside any prescribed neighborhood of a single fraction $q$ in the explicit range
$ 98/1049 < q < 7973/50000. $
The first gives a test with considerable freedom to choose the length. The second lets us fix a fraction before sending the cut size to infinity. Section 13 gives the resulting tests using integers alone.

#sub[Scope]
We prove the implications by a signed local limit theorem for a pair of walks, followed by two different uniformity arguments. The accompanying Lean development verifies these reductions. The unbounded comparison needed to exclude this excess remains open. The quantitative bound $p<0.47$ for the first zero was proved earlier [4].

#note[Sections 1–4 connect the energy to a mean excess. Sections 5–10 pass from a mean to individual counts. Sections 11–13 give the two intervals and their consequences. All source links use the same revision.]
#pagebreak()
#section(1)[The chain and a cut]

On a ring of $N>=3$ sites let $beta_j,gamma_j$ be Majorana operators [1, 2]. They square to the identity and distinct operators anticommute. For $0<=alpha<=1/2$ let
$ R_N (alpha)=sum_j ((1-alpha)beta_j+upright(i)alpha beta_j beta_(j+1) gamma_j), quad H_N=R_N^2/2, $
where the indices are periodic. The limiting minimum energy per site $e(alpha)$ exists and is continuous [3]. Write $p$ for its first zero. Put
$ t=1/alpha-2, quad f(t)=e(1/(2+t)), quad b=1/p-2. $
Thus $b$ is the largest zero of $f$. A *return* means $f(w)>0$ at some $0<w<b$.

#sub[The signed ground value]
Let $N=n+1$. A cut exposes $n$ bits. Write $T_n$ for the matrix that flips the first bit, with $T_0=I$. In the two blocks for a new first bit, the real symmetric cut charge is
$ D_0=(t-1)I, quad D_(n+1)=mat(D_n,t I;t I,-D_n-2T_n). $
Write $Gamma=partial_t D_n$. For $t>0$ the ground space of $D_n^2$ is a line with a strictly positive unit vector $u$. Commutation gives $D_n u=s_n u$. In particular $s_n$ carries a sign. The cut estimate and the comparison with the periodic chain give
$ lim_(n->infinity) (s_n (t)^2)/N=2(2+t)^2 f(t). $
The sign matters when the limit is positive. At fixed $t>0$, $s_n (t)$ increases with $n$. Hence at positive density it is eventually positive and grows like $sqrt(N)$.

#key[
  #lead[An endpoint.] On a return, choose a component of $f>0$ meeting $(0,b)$. Its right endpoint $r<=b$ has $f(r)=0$. We have $r>0.098$ by the known zero interval, and $r<=b<1/0.460135-2$ by the strict bracket. Consequently $q=2r/(2+r)$ lies in the range on page 1.
]

#refnote[#code("Kitaev/Model.lean")[Model] · #code("Kitaev/Cut/Cube.lean")[Cut] · #code("Kitaev/Cut/Length.lean")[Increase with size] · #ext("synthesis/B28Verified")[Bound] · #fr("Rate")[Limit]]
#pagebreak()
#section(2)[Marked walks with free ends]

Set $D=D_n (t)$, $n>=1$, and define
$ W(t)=(1+n(2+t)^2+(t-1)^2)I-D^2. $
This symmetric matrix is a walk on bit strings. A row specifies the starting state. Number the bits from $0$ to $n-1$ and omit every flip outside the string.

#divisions((1.01fr,0.95fr,2.65fr),
 [#lab[Step]],[#lab[Copies]],[#lab[Action]],
 [Ordinary],[One],[Stay.],
 [Ordinary],[Four per site],[If bit $j$ is set, flip $j+1,j+2$. Otherwise stay.],
 [Forward],[Two per site],[If bit $j$ is set, flip $j,j+1$. Otherwise stay.],
 [Reverse],[Two per edge],[Reverse the site moves in the preceding row, keeping all loops and labels.])
Forward and reverse steps are marked. Each has weight $t$. All ordinary steps have weight one. Let $C$ be the forward matrix with one copy per site. Direct expansion of the square gives $W(t)=W(0)+2t(C+C^top)$.

#sub[One distinction]
Write $h$ for the all-ones vector. For walks of length $k$ let $V_k$ count all paths by starting state, and let $Y_k$ count ways to distinguish one forward step. Final states are free. The first step gives the recursions
$ V_0=h, quad Y_0=0, quad V_(k+1)=W V_k, quad Y_(k+1)=W Y_k+2t C V_k. $
Let $H(v)$ denote the empty entry and $S(v)$ the sum over singleton entries. Pair a singleton start with an empty start and put
$ A=S(Y_k)H(V_k), quad B=S(V_k)H(Y_k), quad Z=S(V_k)H(V_k). $

#key[
  #lead[Passing at allowance $d$.] Write $A_i,B_i,Z_i$ for the coefficients of $t^i$. An index passes if $B_i<=A_i+d Z_i$. Otherwise it fails. When $Z_i>0$, the quotient $(B_i-A_i)/Z_i$ is the conditional mean excess of forward steps from the empty start, given $i$ marks across the $2k$ steps.
]
#sub[One bit and one step]
Here $V_1=(5+6t,5+2t)^top$ and $Y_1=(2t,2t)^top$. When both steps are marked, $Z_2=12$, $A_2=12$ and $B_2=4$. Thus the singleton walk averages $2/3$ more forward marks than the empty walk.
#refnote[#ext("arrow/ArrowCopy")[Moves] · #ext("accum/AccumCount")[Counts] · #ext("accum/AccumPairs")[Pairs] · #ext("drift/DriftCounts")[Reference count]]
#pagebreak()
#section(3)[An exact formula for mean excess]

Fix $n,t>0$. Let $s=s_n (t)$ and $lambda$ be the leading eigenvalue of $W$. Ordinary stays and marked moves make $W$ primitive. Put $P=W/lambda$, $X=u u^top$, $R=(S(u))/(H(u))$ and $sigma=u^top Gamma u$. Then $P^k->X$. The empty row reads
$ H(D v)=(t-1)H(v)+t S(v), quad t R=s+1-t. $

#key[
  #lead[Proposition.] With all three polynomials evaluated at $t$,
  $ lim_(k->infinity) (B-A)/Z = (1-sigma)/(2R). $
]
#sub[Proof]
Define $F_0=I$ and $F_(n+1)=mat(F_n,0;2I,-F_n)$. Writing $F=F_n$, block multiplication gives $F+F^top=2Gamma$ and
$ D F+F D=(4n-2+2(n+1)t)I-4C. $
Commuting both sides with $D$ yields $[D,M]=[P,F]$ for $M=(4C)/lambda$. Set $L=D-s I$ and $J_k=sum_(j=0)^(k-1) P^j M P^(k-1-j)$. Commutation of $L$ with $P$ gives
$ L J_k=P^k F-F P^k+J_k L. $
The term $J_k L$ need not vanish. For $k=2l$, split $J_(2l)=J_l P^l+P^l J_l$ and use the identity on the first term only. Since $L X=0$, $L P^l$ decays exponentially and $J_l=O(l)$. Thus
$ L J_(2l) -> (X F-F X)X. $
The identity $J_(2l+1)=J_(2l) P+P^(2l)M$ gives the same limit. Now set
$ v=V_k/lambda^k=P^k h, quad w=Y_k/lambda^k=(t/2)J_k h. $
The empty row gives
$ (2(A-B))/lambda^(2k)= H(v)H(L J_k h)-H(J_k h) H(L v). $
Here $H(F x)=H(x)$ and $X F X=sigma X$. The second product tends to zero and the first tends to $(sigma-1) H(X h)^2$. Division by $Z/lambda^(2k)->R H(X h)^2>0$ finishes the proof.
#refnote[#ext("arrow/ArrowPencil")[Anticommutator] · #ext("drift/DriftExchange")[Exchange] · #ext("drift/DriftProduct")[Determinant] · #ext("drift/DriftMean")[Limit]]
#pagebreak()
#section(4)[Large excess near a return]

Assume a return and keep the endpoint $r$ of §1. Given a left neighborhood of $r$, take $w$ so close to $r$ that $(w,r)$ has positive density throughout. By simplicity of the positive line, $s_n$ is differentiable with $s_n'=sigma$. Indeed, take the inner product of the eigenvector equations at two parameters against the opposite vectors and divide by their overlap. With $L_n=s_n+1-t=t R$, §3 gives the limiting excess
$ E_n (t)=-t/2 (dif)/(dif t) log L_n (t). $

#sub[Logarithmic allowance]
At $w$, $L_n (w)$ grows like a positive multiple of $sqrt(N)$. At $r$, the zero-density cut bound gives $abs(s_n (r))<=2$ and $0<L_n (r)<=3$. Thus
$ integral_w^r (2 E_n (t))/t dif t=log ((L_n (w))/(L_n (r))) >= 1/2 log N-O(1). $
Here and below $log$ without a base denotes the natural logarithm. Given $m>=0$, choose $w$ so that $2m log(r/w)<(log 2)/2$. For all large $n$, continuity gives an open interval inside $(w,r)$ where $E_n>m floor(log_2 N)+1$. The interval may depend on $n$.

#sub[Constant allowance]
Put $g_n=s_n^2/N$, $g=lim g_n$. Since $Gamma^2=N I$, each $g_n (t)-t^2$ is an infimum of affine functions, hence concave. The same holds in the limit. On $(w,r)$, $g$ is positive and locally Lipschitz, and $log g$ tends to $-infinity$ at $r$. For any fixed $d>=0$ there is a differentiability point $x$ with $-(x g'(x))/(4g(x))>d+2$. Otherwise integration on compact subintervals would bound the drop of $log g$.

The concave functions converge uniformly on compact subintervals. Their derivatives at $t->x$ converge to the limiting derivative by bounding them between nearby secants. Here $s_n (t)>0$ for all large $n$ near $x$, by the empty row and $g(x)>0$. Thus $E_n (t)->-(x g'(x))/(4g(x))$ as $n->infinity$ and $t->x$. One closed interval of positive length works for every large $n$, with $E_n>d+1$.
#refnote[The formal proofs use finite differences. See #uc("cascade")[logarithmic allowance], #ext("crowding/CrowdingWindows")[open intervals] and #fr("Force")[fixed allowance].]
#pagebreak()
#section(5)[The location of a typical mark count]

Let $W_1=2(C+C^top)$ and $lambda_n (t)=lambda$. Rayleigh maximization gives a convex function with derivative $lambda_n' (t)=u^top W_1 u$. Define
$ a_n (t)=(t lambda_n' (t))/(lambda_n (t)). $
Both $W(0)$ and $W_1$ have positive expectation on $u$. Thus $0<a_n<1$. At fixed $n$, this value is the limiting mean fraction of marks. Indeed differentiation of $W^k$ inserts $W_1$ in all $k$ positions, and the average of the normalized insertions tends to $X W_1 X$ by $P^k->X$.

The function is continuous by simplicity and strictly increasing. Indeed $lambda_n'$ is positive and nondecreasing while $(lambda_n (t))/t$ strictly decreases, by comparing the matrices $W(0)/t+W_1$. In §§6–10 we show that the sign of the excess transfers to counts within one unit of $2k a_n (t)$.

#sub[Localization at a zero]
Call $i$ *heavy* at $t$ if
$ lambda_n (t)^(2k) <= k(2k+1) B_i t^i. $
Fix $c_- < q < c_+$ with $q=2r/(2+r)$. For $c=c_-$ choose a small negative $h$, and for $c=c_+$ a small positive $h$, so that
$ exp(-c h)(2+r exp(h))^2 < (2+r)^2. $
This follows by differentiating at zero. By §1, $(lambda_n (t))/N$ converges locally uniformly to
$ P_*(t)=(2+t)^2-g(t), quad P_*(r)=(2+r)^2. $
Since $g>=0$, both strict inequalities persist in the form
$ exp(-c h)lambda_n (t exp(h))<=rho lambda_n (t) $
for a common $rho<1$, all large cuts and $t$ in a fixed neighborhood of $r$.

#key[
  #lead[Localization.] At every sufficiently large cut, for all sufficiently large lengths, each heavy fraction lies in $(c_-,c_+)$. Otherwise choose the endpoint with $i h>=2k c h$. Nonnegative coefficients give $B_i t^i <= exp(-2k c h) B(t exp(h))$. For fixed $n$ the norm bound on the $k$ possible insertion positions gives $B(z)<=K_n k lambda_n (z)^(2k)$ uniformly on the relevant compact interval. Heaviness would imply $1<=K_n k^2 (2k+1)rho^(2k)$, impossible for all sufficiently large $k$.
]
#refnote[#sd("Slope")[Mean fraction] · #ext("crowding/CrowdingHeavy")[Weight threshold] · #ext("cluster/ClusterWindow")[Localization]]
#pagebreak()
#section(6)[Pairing two complex walks]

Fix $n,t>0$ for the local limit theorem. Write $a=a_n (t)$, $P=W(t)/lambda$, $X=u u^top$ and $z=t exp(upright(i) theta)$. Put
$ T=(t W_1)/lambda, quad U=P+(exp(upright(i) theta)-1)T, quad Q=(2z C)/lambda. $
Thus $U=W(z)/lambda$ and $a=u^top T u$. In this section $v_j=(V_j (z))/lambda^j$ and $w_j=(Y_j (z))/lambda^j$. Their evolution is
$ v_(j+1)=U v_j, quad w_(j+1)=U w_j+Q v_j. $

#sub[Cancellation at the level of matrices]
For two columns put $x ∧ y=x y^top-y x^top$, using ordinary transpose even for complex arguments. Let $J_j=v_j ∧ w_j$ and let $L$ sum the entries in the singleton rows of the empty column. Then
$ L(J_k)=(B(z)-A(z))/lambda^(2k). $
The recurrence for the skew matrix is exact,
$ J_(j+1)=U J_j U^top+(U v_j) ∧ (Q v_j), quad J_0=0. $
Each single-mark count could be $k$ times the size of an ordinary pair count. This recurrence allows a bound independent of $k$ for the normalized difference.

#key[
  #lead[Why skew symmetry helps.] At angle zero, the map $J |-> P^l J (P^l)^top$ converges to $J |-> X J X$. Its restriction to skew matrices tends to zero since $u^top J u=0$. In fact one fixed power contracts this subspace at *all* angles, by positivity of the real walk.
]
Use the weighted maximum norms
$ norm(v)_u=max_i abs(v_i)/u_i, quad norm(J)_u=max_(i,j) abs(J_(i j))/(u_i u_j). $
The entrywise estimate $abs(U)<=P$ and $P u=u$ give $norm(U v)_u<=norm(v)_u$. They also give $norm(U J U^top)_u<=norm(J)_u$. The next step makes both estimates strict in the respective ranges where we need decay.
#refnote[#pd("Walk")[Complex recursion] · #pd("Read")[Reading the difference] · #pd("Wedge")[Skew contraction]]
#pagebreak()
#section(7)[Bounds on the full circle]

Let $-pi<=theta<=pi$. Choose $l$ so that $P^(l-1)$ and $P^l$ have positive empty columns. We use index $0$ for the empty state.

#sub[Loss away from zero angle]
The empty loop has both ordinary and marked contributions. For $A_0,B_0>0$,
$ (A_0+B_0)^2-abs(A_0+B_0 exp(upright(i) theta))^2=2A_0 B_0 (1-cos theta). $
It follows that $abs(U_(0 0))<=P_(0 0)-delta theta^2$ for some $delta>0$. Since $abs(U^l)<=P^(l-1) abs(U)$, the last factor sends this loss to every row. Hence
$ norm(U^l v)_u <= (1-epsilon theta^2) norm(v)_u $
for some $epsilon>0$ independent of $theta$.

#sub[Loss for a skew matrix]
In a component of $U^l J (U^l)^top$ the two input indices cannot both be zero because $J_(0 0)=0$. The omitted weight in the positive majorant is at least
$ tau=min_(i,j) ((P^l)_(i 0)(P^l)_(j 0) u_0^2)/(u_i u_j)>0. $
The block therefore contracts every skew matrix by a factor $1-tau$. During one block the new terms of §6 contribute at most $K norm(v_j)_u^2$ for some fixed $K$.

Choose $c>0$ small enough that $rho=1-c theta^2>=1/2$, $rho^l>=1-epsilon theta^2$ and $rho^l>=1-tau/2$. The vector bound iterated over blocks gives $norm(v_j)_u<=K' rho^j$. Now
$ norm(J_(j+l))_u<=(1-tau) norm(J_j)_u + K (K')^2 rho^(2j). $
Induction from the first $l$ indices gives $norm(J_j)_u<=K''rho^j$, since $rho^l-(1-tau)>=tau/2$.

#key[
  #lead[Arc estimate.] For $F_k=B-A-d Z$ with any fixed $d$, some $M$ independent of $k$ and $theta$ satisfies
  $ abs(F_k (z)) / lambda^(2k) <= M(1-c theta^2)^k. $
]
#refnote[#pd("Circle")[Loop] · #pd("Loss")[Block] · #pd("Remainder")[New terms] · #pd("Uniform")[Iteration] · #pd("Arc")[Arc estimate]]
#pagebreak()
#section(8)[A quadratic expansion of the leading mode]

Fix a real $y$. In this section $theta=y/sqrt(k)$ and $k->infinity$. Use $P,X,T,U,a$ from §6. Set $delta=exp(upright(i) theta)-1$ so $U=P+delta T$. The inverse $G=(I-P+X)^(-1)$ exists. The matrix being inverted acts as the identity on $u$ and as $I-P$ on its orthogonal complement, where $P$ has spectral radius below one.

#sub[Correcting the projection]
Set
$ Y=G(T X-a X), quad b_2=u^top T Y u, quad Z_2=G(T Y-a Y-b_2 X). $
Both right-hand sides inside the parentheses have columns perpendicular to $u$, and each equals itself times $X$ on the right. Hence $X Y=X Z_2=0$, $Y X=Y$ and $Z_2 X=Z_2$. Define
$ X_delta=X+delta Y+delta^2 Z_2, quad mu=1+a delta+b_2 delta^2. $
The equations $(I-P)Y=T X-a X$ and $(I-P)Z_2=T Y-a Y-b_2 X$ cancel the coefficients of degrees one and two respectively. Thus
$ U X_delta-mu X_delta=delta^3 (T Z_2-a Z_2-b_2 Y)-delta^4 b_2 Z_2=O(abs(delta)^3). $
With $tau=exp(-upright(i) a theta)$ and $D_2=a/2+b_2-a^2/2$, Taylor expansion gives $tau mu=1-D_2 theta^2+O(abs(theta)^3)$. Here $b_2>=0$ since it is the quadratic form of $G$ on $(I-X)T u$. Thus $D_2>0$.

#key[
  #lead[Centered powers.] For every fixed integer $l>=0$,
  $ (tau U)^(k-l)->exp(-D_2 y^2)X. $
]

To see this on $X_delta$, telescope the one-step error. Powers of $tau U$ stay bounded by §6. Powers of $tau mu$ up to $k$ are bounded as well, and $k abs(delta)^3->0$. Since $X_delta->X$ and $(tau mu)^(k-l)->exp(-D_2 y^2)$, this proves the assertion on $X$. On $I-X$ first take a fixed power $j$. Then $(tau U)^j (I-X)->P^j (I-X)$, which is arbitrarily small for large $j$. The remaining powers are uniformly bounded. This proves the full matrix limit.
#refnote[#sd("Inverse")[Inverse] · #sd("Real")[Corrections] · #sd("Taylor")[Expansion] · #sd("Limit")[Powers] · #sd("Gaussian")[Limit]]
#pagebreak()
#section(9)[Centering a signed difference]

We keep $theta=y/sqrt(k)$ and write $g_y=exp(-D_2 y^2)$. For the duration of this section, replace $U,Q$ simultaneously by $tau U,tau Q$ in the recurrences of §6. This multiplies both length-$j$ vectors by $tau^j$ and the skew matrix by $tau^(2j)$. Denote these centered objects by tildes.

#sub[Only the most recent insertions are needed]
Let $J_k^0$ denote the real matrix at angle zero. We claim
$ tilde(J)_k-g_y^2 J_k^0 -> 0. $
Unroll the two recurrences for the last $l$ steps. The older part in the centered walk is
$ (tau U)^l tilde(J)_(k-l) ((tau U)^l)^top. $
By the block estimate of §7, its norm is bounded by a constant times $(1-tau_0)^floor(l/l_0)$, where $l_0$ is the block length and $tau_0$ its contraction loss. The real walk has the same bound. These estimates are uniform in $k>=l$.

For fixed $l$, every vector $tilde(v)_(k-j)$ with fixed $0<=j<=l$ tends to $g_y X h$ by §8. The corresponding real vector tends to $X h$. Each new term is bilinear in two such vectors and uses only a fixed number of matrices whose limits equal the real matrices. Its centered value therefore differs from $g_y^2$ times the real value by a term tending to zero. First take $k->infinity$ and then $l->infinity$ to prove the claim.

#key[
  #lead[Signed limit.] The same factor $g_y^2$ applies to the normalized reference polynomial $Z$. Reading the skew matrix and using §3 gives
  $ (exp(-2upright(i) k a theta) F_k (t exp(upright(i) theta)))/lambda^(2k) -> g_y^2 T_d, $
  $ T_d=((1-sigma)/2-d R) H(X h)^2=R(E_n (t)-d) H(X h)^2. $
]
In particular the limit at each finite $y$ is positive when $E_n (t)>d$. The argument takes the difference before applying the Gaussian approximation. Approximating the two growing counts separately would require a stronger error estimate.
#refnote[#sd("Exterior")[Skew matrix] · #sd("Comparison")[Comparison] · #sd("Read")[Readout] · #sd("Local")[Signed limit]]
#pagebreak()
#section(10)[From a weighted sign to one coefficient]

Keep $n,t>0$ fixed. Write $f_(k,j)=B_j-A_j-d Z_j$ for the coefficients of $F_k$. Consider any sequence of integers $j=j_k$ satisfying $abs(j-2k a)<=1$. Orthogonality of the exponentials gives
$ 2pi (f_(k,j)t^j)/lambda^(2k) = integral_(-pi)^pi exp(-upright(i)j theta) (F_k (t exp(upright(i)theta)))/lambda^(2k) dif theta. $
Substitute $y=sqrt(k) theta$ and extend the integrand by zero outside $[-pi sqrt(k),pi sqrt(k)]$. Its phase factors as
$ exp(upright(i)(2k a-j)y/sqrt(k)) exp(-2upright(i)k a y/sqrt(k)). $
The first factor tends to one, uniformly over the indicated choices of $j$ for each fixed $y$. Section 9 treats the second factor together with the polynomial.

#sub[An integrable bound]
On the interval of integration, §7 gives
$ M(1-c y^2/k)^k <= M/(1+c y^2). $
The right side is integrable on the real line. By dominated convergence,
#key[
  #lead[Local limit.] For every choice within one unit of the mean count,
  $ 2pi sqrt(k) (f_(k,j)t^j)/lambda^(2k) -> T_d integral_(-infinity)^infinity exp(-2D_2 y^2) dif y. $
]

#sub[Failure and weight]
If $E_n (t)>d$ the right side is positive. For all sufficiently large $k$, every indicated $j$ has $f_(k,j)>0$ and is heavy in the sense of §5. Indeed for $d>=0$ we have $B_j>=f_(k,j)$, and the lower bound on $(f_(k,j)t^j)/lambda^(2k)$ is a positive constant times $1/sqrt(k)$. If any choices broke either conclusion at arbitrarily large lengths, selecting them along a subsequence would contradict the limit.

The length threshold at this point depends on $n$ and $t$. The next two sections remove different dependencies.
#refnote[#bd("Index")[Rounding] · #bd("Envelope")[Majorant] · #bd("Limit")[Inversion] · #bd("Failure")[Failure and weight]]
#pagebreak()
#section(11)[A gap that works at every length]

Assume a return, fix a neighborhood $I$ of $q$ and an integer $m>=0$. Choose an interval $(c_-,c_+)$ containing $q$ with closure inside $I$. Apply §5 and choose the neighborhood of $r$ accordingly. With $d=m floor(log_2 (n+1))$, §4 supplies at every sufficiently large cut a closed interval $J$ of positive length within this neighborhood on which $E_n>d+1$. Fix one such cut.

#sub[Making the threshold uniform]
For $K>=1$ let $C_K$ consist of $t in J$ satisfying the following condition. For every $k>=K$ and every integer $j>=0$,
$ abs(j-2k a_n (t)) < 1 quad ==> quad f_(k,j)>0 " and " j " is heavy at " t. $
The conclusion defines a closed set of $t$ for fixed $k,j$. The coefficient is independent of $t$ and the weight comparison is weak. The antecedent defines an open set by continuity, so $C_K$ is closed in $J$.

By §10 the sets $C_K$ cover $J$. The Baire category theorem supplies $x<y$ with $[x,y] subset.eq C_K$ for some $K$. Increase $K$ to enforce the heavy-fraction conclusion of §5. Since $a_n$ is continuous and strictly increasing, every $j/(2k)$ between $a_n (x)$ and $a_n (y)$ equals $a_n (t)$ for some $t in [x,y]$. Thus for $k>=K$ every such index fails, and its fraction belongs to $I$.

#key[
  #lead[Theorem A.] For every sufficiently large $n$ there is a nonempty open interval $J_n subset I$ such that
  $ k>=1, quad j/(2k) in J_n quad ==> quad B_j>A_j+d Z_j. $
  The conclusion holds for every length, including multiples of any witnessing pair $(k,j)$.
]

Indeed the fractions from lengths smaller than $K$ form a finite set in $(0,1)$. Remove them and choose a smaller nonempty open interval in the image. The realizable fractions from lengths at least $K$ are dense there, so this interval can be taken inside $I$.
#refnote[#bd("Uniform")[Closed sets] · #bd("Consecutive")[Consecutive indices] · #bd("Gap")[All lengths] · #bd("Cell")[Grid cell]]
#pagebreak()
#section(12)[One interval across all large cuts]

Keep the return, $q$ and $I$ of §11, and take a fixed integer allowance $d>=0$. By §4 choose $0<x<y<1$ sufficiently close to $r$ that §5 applies and $E_n (t)>d+1$ throughout $[x,y]$ at every sufficiently large cut.

#sub[Separating the two means]
The convex functions $lambda_n/N$ converge to $P_*$ of §5. Using the all-ones trial vector for a lower bound and $D^2>=0$ for an upper bound gives
$ 4+4t<=P_*(t)<=(2+t)^2. $
By convexity the secant slope $Delta=(P_*(y)-P_*(x))/(y-x)$ is positive. Indeed $P_*(x/2)<= (2+x/2)^2<4+4x<=P_*(x)$. Also $x P_*(2)<=16x<2P_*(x)$. By comparison to the chord from $x$ to $2$ we get $x P_*(y)<y P_*(x)$.

At each size the derivative on the left is bounded above by the secant, which in turn is bounded above by the derivative on the right. Passing to limits and using the strict comparison gives
$ limsup_n a_n (x) <= (x Delta)/(P_*(x)) < (y Delta)/(P_*(y)) <= liminf_n a_n (y). $
Take an open interval $J$ with closure strictly inside the middle gap. For every large cut, $J subset a_n ([x,y])$.

#key[
  #lead[Theorem B.] The same nonempty interval $J subset I$ works at every sufficiently large $n$. For each fixed $z in J$, at all sufficiently large $k$, every $j$ with $abs(j-2k z)<1$ satisfies $B_j>A_j+d Z_j$.
]

Indeed choose $t$ with $a_n (t)=z$ and apply §10. By §5 all these fractions lie in the smaller interval $(c_-,c_+)$ used in §11. Their limits lie in its closure, which we choose inside $I$. The threshold for $k$ may depend on $n,z$. No uniform rate of the local limit theorem in the cut size is needed.
#sub[A uniform number of grid points]
If $J$ has width $w>0$, then the grid of mesh $1/(2M)$ contains at least $2M w-1$ consecutive points in $J$. For all sufficiently large $M$ this is at least $M w$. Every such point is covered at the same cuts.
#refnote[#fr("Rate")[Pressure] · #fr("Secant")[Strict comparisons] · #fr("Spread")[Mean gap] · #fr("Shared")[Shared interval]]
#pagebreak()
#section(13)[Three sufficient integer tests]

Let $I=(98/1049,7973/50000)$. A grid cell is the closed interval with endpoints $s/(2M)$ and $(s+1)/(2M)$, where $M>0$. Test only cells strictly inside $I$. Membership of $i/(2k)$ in such a cell amounts to
$ s k <= M i <= (s+1)k. $
#cells()
Each of the following tests suffices. A passing index satisfies $B_i<=A_i+d Z_i$ at the indicated length and cut.

#sub[1. Free choice of length]
Fix $m>=0$ and take $d=m floor(log_2 (n+1))$. For arbitrarily large cuts $n$ and, at each such cut, arbitrarily fine grids, supply one passing example per cell. It may use any $k>=1$. On a return, Theorem A would put an entire cell inside a gap at every sufficiently fine resolution, a contradiction.

#sub[2. Exact multiples on one grid per cut]
Fix $d>=0$. At arbitrarily large cuts $n$, take $M=n$. For every $i/(2n) in I$ show that $i j$ passes at length $n j$ for arbitrarily large $j$. On a return the common interval of Theorem B contains a grid point for every sufficiently large $n$. Exact multiples of this point eventually all fail.

#sub[3. Different cuts in different cells]
Fix $d>=0$. For every minimum cut size $L$, take arbitrarily fine grids. In each cell supply a fraction $i/(2N)$ and a cut $n>=L$ where $i j$ passes at length $N j$ for arbitrarily large $j$. The parameters $N$ and $n$ may depend on the cell. Theorem B gives the same contradiction once $L$ exceeds its cut threshold.

#key[
  #lead[Conclusion.] Any one of these tests implies $e(alpha)=0$ throughout $[p,1/2]$. Their hypotheses at unbounded sizes are open. The hard part is to control the relative number of forward marks while conditioning on the total number of marks in both orientations.
]
#refnote[#bd("Dense")[Free length] · #fr("Rational")[Exact multiples] · #fr("Grid")[Diagonal grid] · #fr("Cells")[Different cuts]]
#pagebreak()
#section(14)[Evidence and verification]

#sub[Independent enumeration]
The #code("extensions/accum/experiment.py")[enumeration] uses the recurrence of §2 with integer coefficients and allowance zero. The #code("extensions/accum/records/counts.log")[run log] covers cuts of 1 through 22 bits, with maximum length depending on size. At 22 bits the largest length tested was nine.

#divisions((1.3fr,1.1fr,1.1fr,1.1fr),
 [#lab[Comparisons]],[#lab[Singleton ahead]],[#lab[Equal]],[#lab[Empty ahead]],
 [249,073],[244,909],[4,164],[0])

Every tie had zero or one mark. These data provide finite checks only. Neither interval proof uses their outcome.

#sub[Lean verification]
The #link(home + "/tree/ea2b337f3fd82b1a510d43830b7ffb6471e57515")[source snapshot] pins the proof files, theorem audits and replay logs. The #uc("synthesis")[build guide] gives the prerequisite build through the zero interval at $t=0.098$. The two final checks are
#block(fill:pale,inset:9pt,width:100%)[```sh
nice -n 10 lake env python3 -B extensions/bandlocal/check.py
nice -n 10 lake env python3 -B extensions/fixedfraction/check.py
```]
The #code("extensions/bandlocal/records/replay.log")[all-length audit] covers 53 statements and replays 1,612 declarations in 183 modules. The #code("extensions/fixedfraction/records/replay.log")[common-interval audit] covers 32 statements and replays 1,669 declarations in 191 modules. The module sets overlap. These checks establish implications for the periodic density, leaving the hypotheses of §13 to be proved.

#sub[References]
#small[
  [1] U. Miura, K. Shimomura and K. Totsuka. Interacting Kitaev chain with $cal(N)=1$ supersymmetry. #link("https://doi.org/10.1103/PhysRevB.109.085141")[Physical Review B 109, 085141 (2024)].#parbreak()
  [2] U. Miura and K. Totsuka. Emergent spacetime supersymmetry in an interacting Kitaev chain with explicit supersymmetry. #link("https://doi.org/10.1103/PhysRevB.111.075136")[Physical Review B 111, 075136 (2025)].#parbreak()
  [3] B. Kuprel. #code("output/pdf/kitaev-bound.pdf")[Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain]. Preprint, December 2026.#parbreak()
  [4] B. Kuprel. #code("output/pdf/B28-strict-bracket.pdf")[Strict bounds on the first zero in the supersymmetric Kitaev chain]. Research note, 31 December 2026.
]
#note[Authorship and AI use. Brett Kuprel directed the project. OpenAI Codex (GPT-6) assisted with the proofs, computations, verification, Lean formalization and writing. This research note has not been peer reviewed.]
