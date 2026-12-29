#set document(date: none, title: "A tighter upper bound for supersymmetry restoration")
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
    #text(font: "Lato", size: 9pt, fill: gray)[Zero density down to 5000/10353 #h(1fr) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 11.2pt, fill: ink, lang: "en")
#set par(leading: 0.6em, spacing: 0.78em, justify: true)
#show heading: it => block(above: 17pt, below: 9pt, text(font: "Lato", size: 13pt, fill: sea, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#let title(body) = block(above: 0pt, below: 13pt, text(font: "Lato", weight: "bold", size: 22pt, fill: ink, body))
#let boxeq(body) = block(width: 100%, fill: rgb("#eef6f5"), inset: (x: 12pt, y: 10pt),
  stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)

#title[A tighter upper bound for \ supersymmetry restoration]
Let $e(alpha)$ denote the limiting ground energy per site of the periodic supersymmetric Kitaev chain. Write $p$ for its first zero on $[0,1/2]$. We obtain

#boxeq[
  $ 0.4601 + 2 dot 10^(-28) < p <= frac(5000,10353) < 0.482952,
    quad e(alpha)=0 quad "for" quad frac(5000,10353) <= alpha <= frac(1,2). $
]

The previous upper bound was $250/517 approx 0.483559$. The key improvement comes from measuring how the number of available cuts changes during a spin flip. We also use longer matrix certificates. The uniform spectral gap is still proved on the original interval $[500/1031,1/2]$. Whether $p<0.47$ and whether the zeros form one interval remain open.

= 1  /  From a charge estimate to the first zero
Set $epsilon=1/alpha-2$. For $n$ free bits, let $T_n$ flip the first bit and put $T_0=I$. The signed charge has the recursion
$ D_0(epsilon) = epsilon - 1, quad
  D_(n+1)(epsilon) = mat(D_n(epsilon), epsilon I; epsilon I, -D_n(epsilon)-2T_n). $
The new estimate, valid for every $n$, is
$ D_n(epsilon)^2 >= 1/16384 I quad (17/250 <= epsilon <= 353/5000). $
The cubic criterion converts a lower bound of $epsilon^3/16$ into trial states with energy bounded independently of length, hence zero density. This threshold is at most $0.0000219934885$ here. The previous proof covers $0 < epsilon <= 17/250$. Since $alpha=1/(2+epsilon)$, the two intervals join at $250/517$ and extend down to $5000/10353$ without assuming a unique transition.

= 2  /  What a flip changes
A block offers 800 possible starts for a run of twelve empty sites. Let $a,b$ be the two vectors of indicators before and after one flip. Write $k=sum_i a_i$, $l=sum_i b_i$, and $Delta=sum_i abs(a_i-b_i)$. Runs may overlap. One flip changes at most 13 tests, so $abs(k-l)<=Delta<=13$.

The cut weights are $s_k a/sqrt(k)$ and $s_l b/sqrt(l)$, with $s_0=0$ and the zero vector used for an empty set. For positive counts an exact identity gives
$ norm(s_k a/sqrt(k) - s_l b/sqrt(l))^2 =
  (s_k - s_l)^2 + frac(s_k s_l, sqrt(k l)) (Delta - (sqrt(k) - sqrt(l))^2). $
It follows by expanding the square and using $2 a dot b=k+l-Delta$. The subtracted square measures the change in the norm of the indicator vector. Keeping it reduces the cost of changing the decision angle. If either count vanishes the parenthesis is zero and the left side is exactly $(s_k-s_l)^2$.

#block(width: 100%, above: 15pt, stroke: (top: 0.5pt+linecolor), inset: (top: 8pt))[
  #tag[A CONSEQUENCE FOR FINITE CHAINS] \
  Every positive root $r$ of $det D_n$ obeys
  $ r >= max(33/500 + sqrt(9/(1000(n+1))), 353/5000 + 1/(128 sqrt(n+1))). $
  The first term dominates through 357 free bits. The new term is stronger from 358 onward.
]
#pagebreak()
#title[Paying less for a change of angle]
= 3  /  Two tests at each count
Let $y_k=k/800$, $X_k=x_0+lambda min(y_k,h)$, and $theta_k=2(arctan X_k-arctan x_0)$. Put $s_k=sin theta_k$, $c_k=cos theta_k$ and $P_k=(5 lambda/3)/(1+X_k^2)$. The chord identity and $abs(X_k-X_l)<=lambda abs(y_k-y_l)$ give
$ (s_k-s_l)^2+(c_k-c_l)^2 <= 36/25 P_k P_l (y_k-y_l)^2. $
For the second envelope we use $Q_k=sqrt(mu)(1-u_k^2)/(1+u_k^2)$ with dyadic $u_k in [0,1]$. At all 801 counts, including zero, we check
#boxeq[
  $ s_k^2 <= k Q_k^2, quad 11/25 P_k^2 (4k+13) <= 800^2 Q_k^2. $
]
The first test bounds the coefficient of the nonnegative parenthesis on page 1 by $Q_k Q_l$. For the second, observe that
$ (sqrt(k)+sqrt(l))^4 <= 4(k+l)^2 <= (4k+13)(4l+13), $
since $(k-l)^2 <= 13(k+l)$. Multiply the second inequalities for $k$ and $l$ and take square roots. Factoring the difference $k-l$ then gives
$ 11/25 P_k P_l (y_k-y_l)^2 <= Q_k Q_l (sqrt(k)-sqrt(l))^2. $
Thus the combined squared change of the cut weights and cosine is bounded by $P_k P_l (y_k-y_l)^2 + Q_k Q_l Delta$. This replaces $2 lambda$ by $5 lambda/3$ in the first envelope, reducing its squared coefficient by $11/36$.

= 4  /  The two interval checks
The matrix inequalities are checked at $epsilon=0.062, 0.066, 0.070, 0.072$. Interpolation includes the quadratic cost between nodes. Each interval has a common energy and noise estimate. Groups of $m$ blocks have $m-1$ internal gaps of 71 positions, so the noise estimate uses $871m-71$ positions.

The initial table uses the exact count on both sides of a cut. In the right block the shift $k/800 mapsto (k+1)/801$ preserves every cell of the 200-cell partition. The identity
$ 1-k/800 = 801/800 (1-frac(k+1,801)) $
therefore permits a larger energy coefficient in each interior row. The boundary has its own test.

#block(above: 10pt, below: 10pt)[
#set text(size: 10.3pt)
#table(columns: (1.45fr, 1fr, 1fr, 1.1fr), align: (left, center, center, center),
  stroke: none, inset: (x: 5pt, y: 6pt), fill: (x,y) => if y == 0 {rgb("#eaf0f4")},
  [#sans[*Interval for*] $epsilon$], [#sans[*After 20 steps*]], [#sans[*Tail cost*]], [#sans[*Remainder*]],
  [$[0.068,0.070]$], [$200/2^17$], [0.0003310], [#box[$>0.0011948$]],
  table.hline(stroke: 0.5pt+linecolor),
  [$[0.070,0.0706]$], [$54/2^17$], [0.0003343], [#box[$>0.0000776$]])
]
Each step doubles the block group. At level 20 the table for left and right contents $L,R$ lies above $c-4((0.3-L)_+^2+(R-0.3)_+^2)$, where the second column gives $c$. Each subsequent loss is at most $3/4$ of the previous upper estimate. Summing this geometric series leaves more than $1/16384$ in both cases. Separate estimates cover the short chains.

#block(width: 100%, above: 10pt, stroke: (top: 0.5pt+linecolor), inset: (top: 7pt))[
  #tag[PROOF FILES] #h(5pt) #text(size: 9.6pt)[See #raw("extensions/depth/") in the B28 sources. #raw("Normalization.lean") proves the cancellation, #raw("DepthInterval.lean") joins the estimates and #raw("DepthBracket.lean") gives the result on page 1.]
]
