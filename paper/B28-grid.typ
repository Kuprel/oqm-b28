#set document(date: none, title: "A sparse test for one transition in the supersymmetric Kitaev chain", author: "Brett Kuprel", keywords: ("B28", "Supersymmetry", "Kitaev chain"))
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
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr) #small[Research note  ·  31 December 2026]
    #v(2pt)
    #ruleline()
  ],
  footer: context [
    #ruleline()
    #v(2pt)
    #small[Brett Kuprel #h(6pt) / #h(6pt) A sparse test for a single transition]
    #h(1fr)#text(font:"Lato", weight:"bold", fill:sea, size:9.5pt)[#counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 13.5pt, fill: ink, lang: "en")
#set par(leading: 0.79em, spacing: 0.91em, justify: true)
#show heading: it => block(above: 0pt, below: 13pt, text(font: "Lato", size: 18pt, fill: ink, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#show link: set text(fill:sea)
#show raw: set text(size:9.8pt)
#let divisions(cols,..items) = align(center,table(columns: cols, align:left+horizon, stroke:none,
  fill:(x,y)=> if y==0 {rgb("#dcefeb")} else if calc.even(y) {rgb("#f2f6f8")},
  inset:(x:7pt,y:5pt),..items))
#let lab(x)=text(size:9.5pt,font:"Lato",weight:"bold",x)
#let home = "https://github.com/Kuprel/oqm-b28"
#let code(file, label) = link(home + "/blob/b204927081eb5b9ccaca8ca574d402f020790e6c/" + file, label)
#let ext(file, label)=code("extensions/" + file + ".lean", label)
#let gr(file, label)=ext("growth/Growth" + file, label)
#let pr(file, label)=ext("probe/Probe" + file, label)
#let ce(file, label)=ext("central/Central" + file, label)
#let uc(file, label)=code("extensions/" + file + "/README.md",label)
#let lineplot() = {
  set text(font:"Lato", size:9.4pt)
  block(width:100%, height:107pt, above:5pt, below:10pt,{
    let at(i) = (i / 12) * 94% + 3%
    place(top+left,dx:at(0),dy:37pt,rect(width:94%,height:3pt,fill:rule))
    place(top+left,dx:at(2),dy:34pt,rect(width:at(10) - at(2),height:9pt,fill:rgb("#dfa35a")))
    for i in range(13) {
      let hit = i < 2 or i == 11
      place(top+left,dx:at(i)-4.2pt,dy:34.2pt,circle(radius:4.2pt,fill:if hit { sea } else {white},stroke:1.2pt+if hit {sea} else {gray}))
    }
    for i in range(2,10) {
      for j in range(1,5) {place(top+left,dx:at(i+j/5)-0.8pt,dy:37pt,rect(width:1.5pt,height:3pt,fill:gold))}
    }
    place(top+left,dx:at(0)-3pt,dy:12pt,[…])
    place(top+left,dx:at(2)-2pt,dy:12pt,[$i$])
    place(top+left,dx:at(10)-15pt,dy:12pt,[$i+8$])
    place(top+left,dx:at(11)-2pt,dy:12pt,[$J$])
    place(top+left,dx:at(12)-4pt,dy:12pt,[…])
    place(top+left,dx:at(2),dy:52pt,line(length:at(10) - at(2),stroke:1pt+gold))
    place(top+left,dx:at(4)+2pt,dy:58pt,text(fill:gold,weight:"bold")[Every intervening ratio is large])
    place(top+left,dx:at(0)-3pt,dy:83pt,text(fill:sea,weight:"bold")[Pass])
    place(top+left,dx:at(2),dy:83pt,text(fill:gray)[Open circles indicate failures])
    place(top+right,dx:-3%,dy:83pt,text(fill:ink)[Increasing index  →])
  })
}

#block(above:0pt,below:14pt,text(font:"Lato",weight:"bold",size:22pt,fill:ink,hyphenate:false)[A sparse test for one transition in the\ supersymmetric Kitaev chain])
#sans[*Brett Kuprel*] #h(1fr) #small[Stanford University]
#v(1pt)
#small[Research note   /   31 December 2026 #h(1fr) #link("https://openquantumproblems.com/p/B28")[Open Quantum Problems B28]]
#v(6pt)
#lead[Abstract.] Let $p$ be the first zero of the ground-energy density of the periodic interacting Kitaev chain. We give a necessary and sufficient condition for the density to vanish throughout $[p,1/2]$. Each test uses integer path counts at $O(sqrt(N))$ prescribed positions on an $N$-site ring. If the density returns to a positive value above $p$, every sufficiently large test must exhibit a long stretch of exponential growth.

#key[
  #lead[Consequence of a return.] There is a fixed integer $d>=4$ such that, for every $m>=8d$ and $N=36m^2$, at least $N^2/(12d)$ consecutive ratios of the normalized counts in §2 exceed
  $ 1/(1-3/d) . $
  The conclusion includes all the indices between the sampled positions.
]
Two ingredients make the sparse test possible. A single coefficient bounds the energy throughout a short coupling interval. A second-moment identity limits how fast a large ratio of adjacent coefficients can fall. Together these give an energy bound from one row and an exact limit for the proportion of missed samples.

#sub[Status of B28]
The #code("extensions/neighborhood/OpenBracket43.lean")[strict bounds] on the first zero give
$ 0.460135 < p < 100000/212943 < 0.47. $
The question of a single transition remains open. The theorems below specify precisely what a counterexample would force at finite sizes. Ruling out the required growth for this walk would settle the question.

#note[The #gr("Return")[main implications] are formalized in Lean. Section 11 gives a verification guide and links to the source, the audit and the kernel replay.]
#pagebreak()
= 1   From the periodic ring to paths

For $N>=3$ take Majorana operators $b_i,c_i$ with the canonical anticommutation relations [1, 2]. In particular $b_i b_j+b_j b_i=2delta_(i j) bold(1)$ and the same holds for the $c$’s, with $b_i c_j+c_j b_i=0$. With indices modulo $N$ the #code("Kitaev/Model.lean")[supercharge] and Hamiltonian are
$ R_N (alpha)=sum_i ((1-alpha)b_i + upright(i) alpha b_i b_(i+1) c_i), quad H_N=R_N^2/2. $
Let $E_N$ be the least eigenvalue of $H_N$. The limit $e(alpha)=lim_(N->infinity) (E_N (alpha))/N$ exists and is continuous [3]. Let $p$ be its first zero in $[0,1/2]$. By the strict bracket [4], it suffices to study the window $I=[11/24,1/2]$.

#sub[The marked walk]
A state is a set of occupied sites of odd cardinality. Choose any initial state. At each step choose a site $i$. A flip toggles both $i+1$ and $i+2$. The sites are on a ring.
#divisions((1.12fr,1.15fr,2.53fr),
 [#lab[Site $i$]],[#lab[Ordinary move]],[#lab[Marked moves]],
 [Occupied],[Flip],[Flip],
 [Empty],[Stay],[Flip or either of two labelled stays])
Put $x=1-2alpha$ and $s=x/(1-x)$, where $0<=x<=1/12$. Give each marked move weight $s$. The single-step matrix $K(s)$ is symmetric and nonnegative. With $k=N^2$, write $c_j$ for the number of length-$k$ paths with $j$ marks and free endpoints. Set
$ Z(x) = (sum_(j=0)^k c_j s^j)/(N^k (1+s)^(2k)), quad rho=1-(2E_N (alpha))/N. $

#key[
  #lead[Walk bound.] $quad rho^k <= Z(x) <= 2^N rho^k, quad 0<=rho<=1.$
]
For $0<x<=1/12$, the #code("Kitaev/PeriodicRows.lean")[odd-sector row formula] gives a strictly positive eigenvector of $K(s)$ with eigenvalue $N(1+s)^2 rho$. In the occupation gauge, writing $z_i$ for the occupation and $F_i$ for the double flip, each row of $K$ is a sum of terms $(1-z_i)(1+2s) f(z)+(z_i+s) f(F_i z)$. Thus $K=N(1+s)^2 (bold(1)-(2H_N)/N)$ in this sector. The positive eigenvector identifies the spectral radius. The sum of the entries of $K(s)^k$ is at least the spectral radius of that power and at most $2^(N-1)$ times it by the Euclidean operator norm. Divide by the normalizing factor. At $x=0$ ordinary moves give row sum $N$ and $E_N (1/2)=0$.

#note[See the #ext("survival/SurvivalState")[eigenvector], #ext("survival/SurvivalBounds")[walk bound] and #ext("survival/SurvivalCount")[count definitions]. The proof uses the physical periodic ground energy.]
#pagebreak()
= 2   Two integer comparisons

For a positive integer $m$ take $N=36m^2$. Use the following row of samples from the right end of $I$ to its left end.
$ beta_i=1/2-i/(24m), quad j_i=H i, quad H=216m^3=k/(6m), quad 0<=i<=m. $
The normalized coefficients and their logarithms are
$ b_j=c_j/(N^k binom(2k,j)), quad h_j=log b_j quad (0<=j<=k). $
A sample #pr("Grid")[passes] when $2^(32N)b_(j_i)>=1$. The ordinary paths give $b_0=2^(N-1)$, so there is a last passing sample, say $J$. For $j>=1$ consider a second comparison
$ Q(d,j): quad d j c_j <= d(2k+1-j)c_(j-1)+ k c_j . $
Call the row _calm at $d$_ when $Q(d,j_i)$ holds for every $1<=i<=J$. Thus the two tests together need at most $2m+1$ distinct integer counts.

#key[
 #lead[Theorem 1.] Write $cal(S)$ for the statement that $e$ vanishes on $[p,1/2]$. Then
 $ cal(S) quad <==> quad forall d>=4 quad exists m>=8d quad "the row is calm at" d. $
 Both $d$ and $m$ range over integers. If $cal(S)$ holds, for each fixed $d$ every sufficiently large row is calm at $d$.
]

#sub[A run of failures]
If a row fails to be calm, §8 will show that $Q(2d,j)$ fails at every index between two samples spaced $floor(m/d)$ positions apart. All samples in this block fail the first test as well.
#lineplot()
#small[Schematic excerpt with $floor(m/d)=8$. The orange segment includes the indices between the sampled positions. The drawing illustrates an implication and uses no measured data.]
#pagebreak()
= 3   Upper bounds from a binomial mode

Write $B_(l,j)(x)=binom(l,j)x^j (1-x)^(l-j)$. The weight of the term with exactly $j$ marks in $Z$ is
$ T_j (x) = (c_j)/(N^k) x^j (1-x)^(2k-j) = b_j B_(2k,j)(x). $
For $0<=x<1$ set $r(x)=floor((2k+1)x)$. For $0<=j<2k$ the difference $B_(2k,j+1)(x)-B_(2k,j)(x)$ is nonnegative if $(2k+1)x>=j+1$ and nonpositive for the reversed inequality. Thus $r(x)$ is a mode. Since the $2k+1$ probabilities sum to one,
$ B_(2k,r(x))(x) >= 1/(2k+1). $
On our grid $x_i=1-2beta_i=i/(12m)$ and $(2k+1)x_i=j_i+x_i$. Thus $r(x_i)=j_i$ exactly. Although there are at most $k$ marks, the comparison distribution has $2k$ trials because each step contributes the factor $(1+s)^2$ in §1.

#sub[An estimate for the log count]
Let $0<x<1$ and $r=r(x)<=k$. The walk bound holds whenever $0<alpha<1/2$ by the same row formula. Taking logarithms, using $2k+1<=4^N$ and $rho<=exp(rho-1)$ gives
$ h_r <= log (2k+1)+N log 2 + k(rho-1) <= 3N - 2N E_N (alpha). $
For any $1<=j<=k$ we can choose $x=j/(2k+1)$ to obtain $h_j<=3N$. In the coupling window we also have the #code("Kitaev/Limit.lean")[finite-ring estimate]
$ abs(E_N (alpha)-N e(alpha))<=sqrt(2)alpha<=3/4. $
It follows that
#key[
 $ h_(r(x))+2k e(alpha)<=5N, quad 0<x<=1/12. $
]

#sub[An estimate from a pass]
If $2^(32N)b_r>=1$, then $h_r>=-32N log 2 >= -32N$. Keeping the factor $log 2$ in the first estimate gives $2 E_N (alpha)<=35 log 2<49/2$. Thus $N e(alpha)<13$. At $x=0$ the density is zero, so the same conclusion holds there.

#note[The #ce("Binomial")[mode argument], #ce("Energy")[energy estimate] and #gr("Scale")[height bounds] hold for every $N>=3$. The next two sections use only the sizes $N=36m^2$.]
#pagebreak()
= 4   Why a small energy forces a pass

Suppose $alpha in I$ and $E_N (alpha)<=1/2$. Put $j=r(x)$. We prove $2^(32N)b_j>=1$. Since $x<=1/12$, we have $5j<=k$.

#sub[Copies and extra moves]
At each site a marked move has exactly the same effect as the ordinary one. Fix one such copy, choosing one of the two stays when the site is empty. At an empty site the two remaining marked moves are called extra moves. Let $a_l$ count paths with $l$ extra moves and the other $k-l$ moves ordinary. Choosing which ordinary moves to replace by marked copies gives
$ c_j=sum_(l=0)^j a_l binom(k-l,j-l). $
In particular $a_0=2^(N-1)N^k$. For $j<=27N$ this suffices, since
$ binom(2k,j)/binom(k,j)=product_(v=0)^(j-1)(2k-v)/(k-v) <=(9/4)^j <=2^(32N). $
The first inequality uses $5j<=k$. We may now assume $j>27N$, so $x>0$.

#sub[Finding a substantial term]
Sum over the copies first. With $w_l (y)=a_l y^l (1-y)^k /N^k$ we have
$ Z(y)=sum_(l=0)^k w_l (y), quad T_j (x)>=w_l (x)B_(k-l,j-l)(x) quad (l<=j). $
Now $rho>=1-1/N$ gives $rho^N>=exp(-5/4)>=1/4$ by $log(1-u)>=-u/(1-u)$ for $0<=u<1$ and $N>=5$. Hence $Z(x)>=4^(-N)$. Since $k+1<=2^N$ for our sizes, some $l$ has $w_l (x)>=8^(-N)$.

#key[
 For this $l$ the walk upper bound at all $0<=y<1$ yields
 $ (w_l (y))/(w_l (x)) <= 16^N < exp(3N). $
]
If $l>j$, then $l>=(2k+1)x$. Changing $x$ to $(3x)/2$ increases $log w_l$ by at least $(2l)/5-(4k x)/7>=(4l)/35>3N$, a contradiction. Here $log(3/2)>2/5$ and $log((1-(3x)/2)/(1-x))>=-x/(2-3x)>=-(4x)/7$. Thus $l<=j$.

#note[See the #ce("Copies")[copy identity], #ce("Small")[short-index bound], #pr("Allowance")[finite energy allowance] and #ce("Cut")[estimate on extra moves].]
#pagebreak()
= 5   The cost of rounding

The selected term in §4 contributes $w_l (x)B_(k-l,j-l)(x)$ to the desired coefficient. We bound this binomial probability from below.

#sub[Location of the selected term]
Put $B=(2k+1)x$, $p_0=l/(k+l)$ and $a=l-(k+l)x$. On the segment with endpoints $x$ and $p_0$, the function
$ y^l (1-y)^k exp((l-(k+l)y)^2/(2B)) $
has a maximum at $p_0$. Indeed its logarithmic derivative in the interior has the sign of
$ (l-(k+l)y) (1-((k+l)y(1-y))/B) . $
The second factor is nonnegative because $(k+l)y<=max((k+l)x,l)<=B$. Continuity covers $p_0=0$. Comparing the endpoint values and applying the bound of §4 at $p_0$ gives $a^2<=6N B$.

#sub[From the deviation to a probability]
Write $L=k-l$, $q=j-l$ and $b=j-2k x$, so $abs(b)<=1$. Then
$ (q-L x)^2=(b-a)^2 <= 21/20 a^2+21 <=18 N L x (1-x). $
For the first inequality use $(a+20b)^2>=0$. For the second, $L>=4k/5$, $1-x>=9/10$ and $k x>=12N$. Thus the last expression is at least $12.96 N k x$, while $6.3N(2k+1)x+21<=12.96N k x$.

At $u=q/L$ the index $q$ is a mode. The inequality $v<=exp(v-1)$ applied to the ratios $u/x$ and $(1-u)/(1-x)$ gives
$ 1/(L+1) <= B_(L,q)(u) <= B_(L,q)(x) exp((q-L x)^2/(L x(1-x))). $
The factor of exponent zero is one when $q=0$. In particular $B_(L,q)(x)>=exp(-18N)/(k+1)>=2^(-29N)$.
#key[
 The desired pass follows from $b_j>=T_j (x)>=8^(-N)2^(-29N)=2^(-32N)$.
]
#note[Lean proves the #ce("Peak")[maximum], #ce("Location")[deviation estimate], #ce("Cost")[rounding bound], #ce("Reverse")[reverse binomial estimate] and #pr("Pass")[pass implication].]
#pagebreak()
= 6   The lengths of the two sets

Put $r_m=1/(48m)$ and $I_i=(beta_i-r_m,beta_i+r_m]$. For any $alpha in I$ with $abs(alpha-beta_i)<=r_m$, a failure proves $e(alpha)>0$, while a pass gives $e(alpha)<1/(2m^2)$.

#sub[Uniformity over a cell]
The bound $abs(alpha-beta_i)sqrt(N)<=1/8$ is the reason for the choice of grid. For two couplings $alpha,beta in I$ one has
$ alpha sqrt(2E_N (beta)) <= beta sqrt(2E_N (alpha))+abs(alpha-beta)sqrt(N). $
Apply the charge at $beta$ to a ground vector at $alpha$ and use $alpha R_N (beta)-beta R_N (alpha)=(alpha-beta)sum_i b_i$, whose norm is $abs(alpha-beta)sqrt(N)$. Dividing by $sqrt(N)$ gives the limiting inequality with $E_N$ replaced by $e$ and the last factor $sqrt(N)$ removed.

If $e(alpha)=0$, the #uc("surface")[surface estimate] gives $E_N (alpha)<=alpha^2$. Hence $sqrt(2E_N (beta_i))<=sqrt(2) beta_i+1/(8alpha)<=1$. Sections 4–5 prove the pass. Conversely a pass implies $N e(beta_i)<13$ by §3. The reversed limiting inequality gives
$ sqrt(2N e(alpha)) <= (alpha sqrt(26)+1/8)/beta_i <6. $

#sub[Counting missing samples]
Let $G_m$ be the set of passing indices and $A_m=union_(i in G_m) I_i$. These cells are disjoint. Every zero in $I$ belongs to $A_m$. Each point of positive density in $I$ is eventually outside $A_m$, as is every fixed point outside $I$. Dominated convergence on $[0,1]$ gives
$ (abs(G_m))/(24m) --> |{alpha in I: e(alpha)=0}|, $
where the right side denotes Lebesgue measure. The cell containing $p$ passes, so $beta_J-r_m<p$. Also $N e(beta_J)<13$, so all limit points of $beta_J$ are zeros. Hence $beta_J->p$.

#key[
 With $M_m=J+1-abs(G_m)$, subtraction gives
 $ M_m/(24m) --> |{alpha in [p,1/2]: e(alpha)>0}|. $
]
#note[See #pr("Charge")[charge comparison], #pr("Energy")[cell bounds], #pr("Length")[measure convergence], #pr("Extent")[last pass] and #pr("Omitted")[the subtraction formula].]
#pagebreak()
= 7   Why a large ratio persists

Give equal probability to each path with $j$ marks. Under this law, let $I_j$ be the mean number of extra moves. The weights from §4 are
$ W_l (j)=a_l binom(k-l,j-l), quad I_j=c_j^(-1)sum_l l W_l (j), $
with $W_l (j)=0$ for $l>j$. The elementary identity
$ (j+1-l)W_l (j+1)=(k-j)W_l (j) $
is valid also at $l=j+1$. Sum it first as written, then after multiplication by $l$. Eliminating the first moment gives
#key[
 $ (j+1-I_(j+1))c_(j+1) &= (k-j)c_j, \
 sum_l (l-I_(j+1))^2 W_l (j+1) &= (k-j)c_j (I_(j+1)-I_j). $
]
Thus $I_j$ cannot decrease as $j$ increases.

#sub[Normalizing the first identity]
For $0<=j<=k$ put
$ D_j=(1+k/(k-j+1))I_j-(k j)/(k-j+1). $
The first identity gives $(j-D_j)c_j=(2k+1-j)c_(j-1)$ for $j>=1$. Equivalently,
$ (j-D_j)b_j=j b_(j-1), quad Q(d,j) <==> d D_j<=k. $
Since all counts are positive, $D_j<j$. Positive $D_j$ is precisely an increase in the normalized count.

#sub[Persistence]
In the formula for $D_j$ the first summand is nondecreasing. The derivative of $k y/(k-y+1)$ on $[0,k/4]$ is $k(k+1)/(k-y+1)^2<=2$. Hence
$ D_i<= D_j +2(j-i) quad (0<=i<=j<=k/4). $
In particular $d D_i>k$ forces $2d D_j>k$ whenever $4d(j-i)<=k$ in this range. The next section makes use of all these intermediate indices.

#note[The #gr("Mean")[first moment], #gr("Variance")[variance identity], #gr("Persist")[persistence inequality] and #gr("Gain")[integer form] are proved independently of the size of the grid.]
#pagebreak()
= 8   From one failure to a long run

Write $Delta h_j=h_j-h_(j-1)$ for $j>=1$. The relation in §7 gives
$ Delta h_j=-log(1-D_j/j)>=D_j/j . $
If $D_j<=epsilon j$ and $0<=epsilon<=1/2$, we also have $Delta h_j<=2epsilon$. Indeed $-log(1-epsilon)<=epsilon/(1-epsilon)$ by applying $log z<=z-1$ to $z=1/(1-epsilon)$.

#sub[A bound at a passing index]
Suppose $d>=4$, $N>=400d^2$ and $1<=i<=k/6$. If $2^(32N)b_i>=1$, then $Q(d,i)$ holds. Indeed, if $d D_i>k$, consider the next $R=100d N$ indices. We have $4d R<=k$ and $i+R<=k/4$. By persistence, $2d D_j>k$ at each such index. Therefore
$ h_(i+R)-h_i >=R/(2d)=50N. $
This contradicts $h_i>=-32N$ and $h_(i+R)<=3N$ from §3.

#key[
 #lead[Run lemma.] Let $m>=8d$, $d>=4$. Suppose $Q(d,j_i)$ fails at some $1<=i<=J$. Write $v=i+floor(m/d)$. Then $v<J$, every sample from $i$ to $v$ fails to pass, and $Q(2d,j)$ fails at every integer $j_i<=j<=j_v$.
]
Indeed $4d(j_v-j_i)<=4H m<=k$. Persistence applies up to the smaller of $j_J$ and $j_v$, since $j_J<=k/6$. The bound at a passing index applies with $2d$ in place of $d$ because $N=36m^2>=400(2d)^2$. Thus no sample in this range passes. The sample $J$ itself passes, forcing $v<J$.

#sub[The size of the increase]
For $j_i<=j<=j_v$ we have $1>D_j/j>k/(2d j)>=3/d$. Hence
$ b_j / b_(j-1) > 1/(1-3/d). $
Since $m/d>=8$ we have $floor(m/d)>=m/(2d)$. The number of consecutive steps is $1+H floor(m/d)>=k/(12d)$. Even on the sparse grid there are $1+floor(m/d)>m/d$ missed samples.

#note[See #gr("Score")[bounds on increments], #gr("Gain")[the passing-index estimate], #gr("Grid")[the run lemma] and #gr("Omissions")[its counting consequence].]
#pagebreak()
= 9   The energy bound from a calm row

#key[
 #lead[Theorem 2.] Let $d>=4$, $m>=8d$. Assume this row is calm at $d$. For $beta_J<=alpha<1/2$ and $d(1-2alpha)>=4$, we have
 $ 4d(1-2alpha)e(alpha)<=1. $
]

#sub[Controlling the steps that were skipped]
For any $1<=j<=j_J$, take the first sampled index $j_i>=j$. Then $i>=1$ and $j_i-j<=H$. By persistence and the assumed comparison at $j_i$,
$ d D_j <= d D_(j_i) +2d H <= k+2d H <=(4k)/3. $
This is the only step in the energy estimate where the sampled comparisons are used.

Put $x=1-2alpha$ and $r=r(x)$. Since $beta_J<=alpha$ we have $r<=j_J$. Also $k x>=d x>=4$ and $r>=(2k+1)x-1>=k x$. For any $r<j<=j_J$,
$ D_j <= (4k)/(3d) <= 4/(3d x) j . $
The coefficient $4/(3d x)$ is at most $1/2$. The upper increment bound in §8 therefore yields
$ 3d x (h_(j_J)-h_r)<=8(j_J-r). $

#sub[Using the two ends of the sum]
The mode estimate in §3 gives $h_r<=5N-2k e(alpha)$. Since $J$ passes, $h_(j_J)>=-32N$. It follows that
$ 6d x k e(alpha)<=111d x N +8j_J. $
Now $666d x<=N$ by $x<=1/12$ and $m>=8d$. Also $6j_J<=k$. Substituting these inequalities gives
$ 6d x k e(alpha)<=k/6+(4k)/3=(3k)/2. $
Division by $(3k)/2$ completes the proof.

A failure of the energy bound at one coupling therefore certifies an integer ratio violation somewhere on the same row. To apply this observation we only have to make sure the last passing sample lies to the left of the coupling in question. The location estimate of §6 does exactly that.

#note[See #gr("Control")[rounding up to a sample and summing increments] and #gr("Density")[the energy estimate]. Only one finite row is needed for this bound. No rates of thermodynamic convergence beyond §3 enter here.]
#pagebreak()
= 10   Proof of the criteria

#sub[If there is a single transition]
Assume $cal(S)$. The limit in §6 gives $M_m/m->0$. For each fixed $d>=4$ this yields $d M_m<m$ on every sufficiently large row. Any failure of calmness on such a row would, by §8, force $d M_m>m$. This proves the forward direction of Theorem 1, including the eventual assertion.

#sub[If the density returns to a positive value]
Suppose $cal(S)$ fails. Take $alpha in (p,1/2)$ with $e(alpha)>0$. Put $x=1-2alpha>0$. Fix one integer $d>=4$ large enough that
$ d(alpha-p)>=1, quad d x>=4, quad 4d x e(alpha)>1. $
For any $m>=8d$, the last passing sample satisfies
$ beta_J < p+1/(48m) <= alpha. $
Calmness would contradict Theorem 2. Thus this same $d$ forces a failure of calmness for every $m>=8d$. This proves the reverse direction of Theorem 1.

#key[
 #lead[Theorem 3.] A _run_ means a block with all the conclusions of the run lemma in §8, for some $i>=1$ and $v=i+floor(m/d)$. Then
 $ cal(S) quad <==> quad forall d>=4 quad exists m>=8d quad "the row contains no run". $
]
If $cal(S)$ holds, the missing fraction rules out every run on sufficiently large rows. Otherwise the single integer $d$ just chosen forces a run on each row $m>=8d$. In particular it forces the consecutive growth asserted on page 1.

#sub[What remains to be proved]
It would suffice to show that, for each $d>=4$, at least one row $m>=8d$ has no block of the indicated length with all ratios above $1/(1-3/d)$. Such a bound could allow isolated increases. A proof for a finite list of $d$ would leave open a return of small positive height. For example, if $x=0.07$ and the density were $10^(-5)$, the energy condition alone would require $d>=357143$. This illustrates why the estimates alone do not lead to a small exhaustive computation.

#note[See #gr("Omissions")[eventual calmness] and #gr("Return")[the quantitative obstruction, ratio criterion and block criterion]. The proof uses only the first-zero property and $p>=11/24$ from the existing bracket.]
#pagebreak()
= 11   Verification and references

#sub[Lean formalization]
Use the #link(home + "/tree/b204927081eb5b9ccaca8ca574d402f020790e6c")[source snapshot] with Lean 4.38.0-rc2 and the pinned Mathlib. Build the base project as in the #code("README.md")[repository instructions]. To check the new arguments from the repository root, run
#block(width:100%,inset:10pt,fill:rgb("#f0f4f6"))[
  #raw("nice -n 10 lake env python3 -B extensions/growth/check.py")
]
The #code("extensions/growth/check.py")[checker] rebuilds 75 modules, including 64 prerequisites. It then runs the #gr("Audit")[axiom audit] for all 52 new theorems and a separate kernel replay. The #code("extensions/growth/records/replay.log")[record] reports 964 checked declaration types. The allowed axioms are propositional extensionality, classical choice and quotient soundness.

#divisions((1.28fr,2.12fr),
 [#lab[Sections]],[#lab[Lean entry points]],
 [1–3. Walk and mode],[#uc("survival")[Walk] · #uc("central")[Single coefficient] · #gr("Scale")[Energy]],
 [4–6. Cells and limits],[#pr("Pass")[Nearby zeros] · #pr("Rows")[Rows] · #pr("Criterion")[Measure criterion]],
 [7–8. Consecutive counts],[#gr("Variance")[Variance identity] · #gr("Grid")[Growth along a block]],
 [9–10. Main implications],[#gr("Density")[Calm.density] · #gr("Return")[return_runs and both criteria]])
#v(4pt)
The first-zero input to these theorems can be obtained from the #code("extensions/neighborhood/OpenBracket43.lean")[strict bounds]. The present check is independent of the large certificate for the upper endpoint. It uses no table of numerically evaluated path counts.

#sub[References]
#small[
  [1] U. Miura, K. Shimomura and K. Totsuka. Interacting Kitaev chain with $cal(N)=1$ supersymmetry. #link("https://doi.org/10.1103/PhysRevB.109.085141")[Physical Review B 109, 085141 (2024)].#parbreak()
  [2] U. Miura and K. Totsuka. Emergent spacetime supersymmetry in an interacting Kitaev chain with explicit supersymmetry. #link("https://doi.org/10.1103/PhysRevB.111.075136")[Physical Review B 111, 075136 (2025)].#parbreak()
  [3] B. Kuprel. #code("output/pdf/kitaev-bound.pdf")[Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain]. Preprint, December 2026.#parbreak()
  [4] B. Kuprel. #code("output/pdf/B28-strict-bracket.pdf")[Strict bounds on the first zero in the supersymmetric Kitaev chain]. Research note, 31 December 2026.
]
#note[Authorship and AI use. Brett Kuprel directed the project. OpenAI Codex (GPT-6) assisted with the proofs, computations, verification, Lean formalization and writing. This research note has not been peer reviewed.]
