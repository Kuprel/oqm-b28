#set document(date: none, title: "Cut weights and the first zero of the energy density")
#let ink = rgb("#142f45")
#let sea = rgb("#006a63")
#let gray = rgb("#486071")
#let linecolor = rgb("#b9d2d0")
#let sans(body) = text(font: "Lato", body)
#let tag(body) = text(font: "Lato", fill: sea, weight: "bold", size: 9pt, tracking: 0.6pt, body)
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 22mm),
  header: context [
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr)
    #text(font: "Lato", fill: gray, size: 9pt)[Supplementary note · Interacting Kitaev chain]
    #v(2pt)
    #line(length: 100%, stroke: 0.6pt + linecolor)
  ],
  footer: context [
    #line(length: 100%, stroke: 0.6pt + linecolor)
    #v(3pt)
    #text(font: "Lato", size: 9pt, fill: gray)[Zero density down to 50000/103553 #h(1fr) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 11.2pt, fill: ink, lang: "en")
#set par(leading: 0.6em, spacing: 0.78em, justify: true)
#show heading: it => block(above: 17pt, below: 9pt, text(font: "Lato", size: 13pt, fill: sea, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#let title(body) = block(above: 0pt, below: 13pt, text(font: "Lato", weight: "bold", size: 22pt, fill: ink, body))
#let boxeq(body) = block(width: 100%, fill: rgb("#eef6f5"), inset: (x: 12pt, y: 10pt),
  stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)

#title[Cut weights and the first zero \ of the energy density]
Let $e(alpha)$ be the limiting ground energy per site of the periodic supersymmetric Kitaev chain and let $p$ be its first zero on $[0,1/2]$. We prove
#boxeq[
  $ 0.4601+2 dot 10^(-28)<p <= 50000/103553 < 0.482845, quad
  e(alpha)=0 quad (50000/103553 <= alpha <= 1/2). $
]
The previous upper bound was $5000/10353$. The improvement comes from including a coordinate in the cut weights that cancels an energy term in the estimate for a spin flip. No assumption about uniqueness of the transition enters the argument.

= 1  /  From a signed charge to zero density
Set $epsilon=1/alpha-2$. For $n$ free bits, let $T_n$ flip the first bit and put $T_0=I$. The signed charge satisfies
$ D_0(epsilon)=epsilon-1, quad
  D_(n+1)(epsilon)=mat(D_n(epsilon),epsilon I;epsilon I,-D_n(epsilon)-2T_n). $
We establish the following bound for every $n$ on the interval adjoining the previous result.
$ D_n(epsilon)^2 >= 1/16384 I quad (353/5000 <= epsilon <= 3553/50000). $
The cubic criterion requires a lower bound of $epsilon^3/16$, at most $0.0000224261966885$ here. It yields trial states with energy bounded independently of length, so the limiting energy density vanishes. This extends the zero interval from $5000/10353$ down to $50000/103553$.

= 2  /  A distance bound from finitely many pairs
Each block offers 800 possible starts for a run of twelve empty sites. Let $a,b$ be the indicator vectors before and after one flip. Write $k=sum_i a_i$, $l=sum_i b_i$, and $Delta=sum_i abs(a_i-b_i)$. We have $abs(k-l)<=Delta<=13$ and $2a dot b=k+l-Delta$. For the constant $C=419068087026104/2^44$, use the unit vector
$ w(a)=(r_k,sqrt(C) g_k,u_k a), quad r_k=sqrt(1-C g_k^2-k u_k^2). $
We check $0<=u_k<=g_k$ and $0<=R_k<=r_k$ at each count. The data $u_k,g_k,R_k$ are multiples of $2^(-40)$, so squaring gives a rational test. For all 10,322 pairs with $0<l-k<=13$ we verify
$ 2<=2(R_k R_l+C g_k g_l+k u_k u_l)+(l-k)g_k g_l. $
Suppose $k<=l$. The expression $norm(w(a)-w(b))^2-g_k g_l Delta$ is affine in $Delta$ with slope $u_k u_l-g_k g_l<=0$. At $Delta=l-k$ it is nonpositive by the pair test, or zero by normalization if $k=l$. Thus even flips from zero hits satisfy
$ norm(w(a)-w(b))^2 <= g_k g_l Delta. $
#block(width: 100%, above: 18pt, stroke: (top: 0.5pt+linecolor), inset: (top: 8pt))[
  #tag[THE TARGET AT 0.47] \
  Let $a_n$ and $b_n$ be the smallest and largest positive roots of $det D_n$. Both decrease strictly with $n$. The limiting-root theorem gives $p=1/(2+lim_(n -> infinity) b_n)$. The target $p<0.47$ therefore requires $lim_(n -> infinity) b_n > 6/47$. Page 2 gives a separate lower bound on $a_n$ for finite chains.
]
#pagebreak()
#title[Canceling the energy cost]
= 3  /  The second coordinate
Let $H$ be the quadratic form of $D_n^2$ and $N_f$ the sum over flips with the off-diagonal weights of $-D_n^2$, the factor $f$, and the product of amplitudes at the two configurations, divided by two for double counting. For $psi>=0$ write $g psi$ for pointwise multiplication by $g_(k(x))$. Splitting $psi$ with the unit vector on page 1 gives
$ sum_j H(w_j psi) &= H(psi)+N_(norm(w(a)-w(b))^2)(psi) \
  &<= H(psi)+N_Delta(g psi) \
  &<= H(psi)+sum_x kappa(k(x))g_(k(x))^2 psi(x)^2 + C H(g psi). $
The first inequality uses the nonnegative flip weights, the second the noise certificate with $kappa(k)=800 nu + delta k + c$. The coordinate $sqrt(C) g_k$ contributes exactly $C H(g psi)$ on the left. Cancel it and drop $H(r psi)>=0$. Each remaining coordinate is supported on an allowed cut. Numbering positions from one, the sum of $k$ available positions is at least $k(k+1)/2$. The resulting lower bound per configuration, with right content $y$, is
#boxeq[
  $ k u_k^2 (E (1-y) - w_2 - d(800-(k+1)/2)) - (800 nu + delta k + c) g_k^2. $
]
The pair tests already account for changes in $g$. This leaves the weights free to vary with the count subject to those tests and normalization.

= 4  /  From two blocks to an arbitrary chain
Interpolate the four energy and noise certificates at $0.070$ and $0.072$ with fractions $3/10$ and $53/100$, retaining the quadratic correction. Check the displayed lower bound against the initial table for all 801 counts and 200 right cells. Separate tests cover the boundaries. After 20 doublings the table for contents $L,R$ lies above $58/2^17-4((0.3-L)_+^2+(R-0.3)_+^2)$. Summing the costs on all larger scales leaves
$ 58/131072 - 421/1250000 = 541209/5120000000 > 1/16384. $
The short-chain estimates cover $n<=1000$. Together these prove the bound on page 1.

= 5  /  What is known at 0.47
At $a=9/125$ the hard right boundary gives $D_n(a)^2 >= (h-d_0(n-6)) I$ for $n>=6$, with $h=247781/524288$ and $d_0=1643843699/2^44$. At a positive determinant root $t$, apply this to a kernel vector and use $(D_n(t)-D_n(a))^2=(n+1)(t-a)^2 I$. Then
$ h+7 d_0 <= (n+1)((t-a)^2+d_0). $
Every positive root exceeds $0.0706$. Thus if $t<=6/47$, then $abs(t-a)<=6/47-a$, contradicting the inequality through $n+1=148$ sites. Monotonicity covers the shortest chains. The companion note #raw("extensions/finite/finite.pdf") extends the check at $0.47$ to 512 sites. The limiting question remains open.

#block(width: 100%, above: 10pt, stroke: (top: 0.5pt+linecolor), inset: (top: 7pt))[
  #tag[PROOF FILES] #h(5pt) #text(size: 9.6pt)[In #raw("extensions/lift/"), see #raw("LiftCut.lean") for the cancellation, #raw("LiftBracket.lean") for the first zero and #raw("LiftFinite.lean") for the finite inequalities.]
]
