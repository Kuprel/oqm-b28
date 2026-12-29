#set document(date: none, title: "The zero interval of the supersymmetric Kitaev chain")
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
    #text(font: "Lato", size: 9pt, fill: gray)[Zero density down to 500/1039 #h(1fr) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 12.1pt, fill: ink, lang: "en")
#set par(leading: 0.71em, spacing: 0.78em, justify: true)
#show heading: it => block(above: 17pt, below: 9pt, text(font: "Lato", size: 13pt, fill: sea, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#let title(body) = block(above: 0pt, below: 13pt, text(font: "Lato", weight: "bold", size: 22pt, fill: ink, body))
#let boxeq(body) = block(width: 100%, fill: rgb("#eef6f5"), inset: (x: 12pt, y: 10pt),
  stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)

#title[Zero density from 500/1039 to 1/2]
Let $e(alpha)$ be the limiting ground energy per site of the periodic supersymmetric Kitaev chain. Denote its first zero on $[0,1/2]$ by $p$. We obtain
#boxeq[
  $ 0.4601 + 2 dot 10^(-28)<p<=500/1039<0.481232, quad
  e(alpha)=0 quad (500/1039<=alpha<=1/2). $
]
The upper bound improves by $173500/107591567$ over the previous endpoint $50000/103553$. The lower bound carries over from the spin estimates. The number of transitions remains open.

= 1  /  The charge and the cut
Write $epsilon=1/alpha-2$ and $g=1+epsilon$. On $n$ free bits let $T_n$ flip the first bit, with $T_0=I$. Define the signed charge by
$ D_0=epsilon-1, quad D_(n+1)=mat(D_n,epsilon I;epsilon I,-D_n-2T_n). $
We bound the quadratic form $H$ of $D_n^2$. Its off-diagonal terms flip neighboring bits, with a single flip at the right end. Let $A_i$ mark 12 consecutive zeros starting at $i>=1$ and write $x_j$ for the bit at position $j$, with $x_(-1)=0$.

On states supported on $A_i=1$ all flips meeting the run have zero expectation. The diagonal terms in the run contribute $12epsilon^2+4g x_(i-1)$. Completing a partial charge square with terminal parameter 1 on the left leaves $epsilon^2+4epsilon x_(i-2)$. Thus we can retain the entire charge square on the right plus
$ 13 epsilon^2 + F_i, quad F_i=4g x_(i-1)+4 epsilon x_(i-2). $

The position of the run matters. A later cut leaves fewer sites before the next block. The estimate at position $j$ in a block, numbered from one, is $E(1-y)-w_2-d(800-j)+F_i$ where $y$ is the fraction of hits in the next block. Here $w_2$ already includes the benefit of $13 epsilon^2$.

= 2  /  Two estimates of the same flip cost
In a block with 800 possible starts, let $k=sum_i A_i$. For a flip joining configurations $x,x'$, let $Delta=sum_i abs(A_i(x)-A_i(x'))$. Write $N(phi)$ for the quadratic form that sums the flip weights times $Delta phi(x) phi(x')$ over the directed flips. Two families of matrix inequalities bound it on nonnegative vectors by $C H(phi)$ plus the expectation of either diagonal function
$ L_0(k), quad L_1(k)+sum_i A_i F_i, quad L_j(k)=800nu_j+delta_j k + c_j. $
Here $C=419068087026104/2^44$. For the second family add $5-F_i>=0$ on each hit and increase $delta_1$ by 5. The diagonal correction involves just eight assignments of the two preceding bits and a spectator bit.

#block(width: 100%, above: 14pt, stroke: (top: 0.5pt + linecolor), inset: (top: 8pt))[
  #tag[WHY TWO ESTIMATES] #h(6pt) The correction reduces the affine cost on configurations with many cuts. The ordinary estimate still controls changes near zero hits. Page 2 shows how to combine them with a single unit vector.
]
#pagebreak()
#title[From the cut to all lengths]
= 3  /  A vector with two noise coordinates
If $a$ and $b$ are the hit vectors on either side of a flip, write $k=sum_i a_i$ and $l=sum_i b_i$. Then $abs(k-l)<=Delta<=13$ and $2a dot b=k+l-Delta$. Use
$ w(a)=(r_k,sqrt(C) g_k,sqrt(C) t_k,u_k a), quad
r_k=sqrt(1-C(g_k^2+t_k^2)-k u_k^2). $
The stored numbers $R_k,g_k,t_k,u_k$ are nonnegative multiples of $2^(-40)$. We check $R_k<=r_k$, $g_k<=u_k$ and $u_k u_l<=G_(k l)=g_k g_l+t_k t_l$. For the 10,322 pairs with $0<l-k<=13$, check
$ 2<=2(R_k R_l+k u_k u_l)+(2C+l-k)G_(k l). $
The difference $norm(w(a)-w(b))^2-Delta G_(k l)$ is affine in $Delta$ with nonpositive slope. At $Delta=abs(k-l)$ the pair test or normalization makes it nonpositive. This bounds the localization error by $N(g_k psi)+N(t_k psi)$.

Splitting $H(psi)$ among the coordinates gives back the two energy terms $C H(g_k psi)$ and $C H(t_k psi)$. Use the corrected estimate on the first. The term $g_k^2 sum_i A_i F_i$ is covered by $u_k^2 sum_i A_i F_i$ from the cuts. The smallest sum of $k$ distinct positions numbered from one is $k(k+1)/2$. With $y$ the content of the next block, this leaves
#boxeq[
  $ k u_k^2 (E(1-y)-w_2-d(800-(k+1)/2))-g_k^2 L_1(k)-t_k^2 L_0(k). $
]

= 4  /  From two blocks to the limiting first root
We test 801 counts against 200 right cells and double the block size 20 times. The remaining scales cost at most $1/2048$. At $epsilon=0.078$ the margin is $740/2^17-1/2048>1/200$. To cover $[0.071,0.078]$, interpolate the matrix estimates using the additional energy nodes $0.071,0.074$ and the two noise nodes $0.070,0.071$. For every pair of nodes, the endpoint margins $A,B$ and curvature cost $L$ satisfy $A,B>=0$ and either $L<=A+B$ or $(L-A-B)^2<=4A B$. This proves $(1-t)A+t B>=L t(1-t)$ for every mixing fraction $0<=t<=1$.

The uniform margin is $353/2^17-1/2048>1/500$. Separate tests cover short chains.

Thus $D_n^2>=I/500$ on the whole interval. The previous proof already excludes positive determinant roots through $0.07106$. The limiting first root is at least $0.078$, giving the claimed zero interval.

#block(width: 100%, above: 9pt, stroke: (top: 0.5pt + linecolor), inset: (top: 7pt))[
  #tag[PROOF FILES] #h(5pt) #text(size: 9.6pt)[See #raw("extensions/credit/CreditBracket.lean") for the endpoint and #raw("extensions/band/BandBracket.lean") for the interval. Both directories include exact arithmetic checks.]
]
