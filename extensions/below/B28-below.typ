#set document(date: none, title: "The first zero lies below 0.47 in the supersymmetric Kitaev chain", author: "Brett Kuprel", keywords: ("B28", "Supersymmetry", "Kitaev chain"))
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
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr) #small[Version 1.8.0  ·  30 December 2026]
    #v(2pt)
    #ruleline()
  ],
  footer: context [
    #ruleline()
    #v(2pt)
    #small[Brett Kuprel #h(6pt) / #h(6pt) Supersymmetry restoration in the Kitaev chain]
    #h(1fr)#text(font:"Lato", weight:"bold", fill:sea, size:9.5pt)[#counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 13.0pt, fill: ink, lang: "en")
#set par(leading: 0.77em, spacing: 0.91em, justify: true)
#show heading: it => block(above: 0pt, below: 13pt, text(font: "Lato", size: 18pt, fill: ink, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#show link: set text(fill:sea)
#show raw: set text(size:9.8pt)
#let divisions(cols,..items) = align(center,table(columns: cols, align:left+horizon, stroke:none,
  fill:(x,y)=> if y==0 {rgb("#dcefeb")} else if calc.even(y) {rgb("#f2f6f8")},
  inset:(x:7pt,y:5pt),..items))
#let lab(x)=text(size:9.5pt,font:"Lato",weight:"bold",x)
#let home = "https://github.com/Kuprel/oqm-b28"
#let code(file, label) = link(home + "/blob/v1.8.0/" + file, label)
#let proof(file, label) = code("extensions/below/proof/" + file + ".lean", label)
#let direct = "extensions/below/B28Quantitative.lean"
#let bracket = "extensions/below/InsetRidgeBracket.lean"
#let one = "extensions/below/proof/conclusion/InsetWaveResult.lean"
#let diagram() = {
  set text(font:"Lato", size:9.4pt)
  block(width: 100%, height: 73pt, above: 8pt, below: 8pt, {
    let x(q) = (q - 0.45) / 0.05 * 100%
    let start = x(0.460135)
    let stop = x(500/1049)
    let u = x(50000/106383)
    place(top+left,dy:27pt,rect(width:100%,height:6pt,fill:rgb("#dee6e9")))
    place(top+left,dy:27pt,rect(width:start,height:6pt,fill:ink))
    place(top+left,dx:start,dy:27pt,rect(width:u - start,height:6pt,fill:rgb("#dda453")))
    place(top+left,dx:stop,dy:27pt,rect(width:100% - stop,height:6pt,fill:sea))
    place(top+left,dy:4pt,[Positive density])
    place(top+left,dx:start + 6pt,dy:4pt,text(fill:gold)[First zero])
    place(top+left,dx:u - 7pt,dy:4pt,text(fill:sea,weight:"bold")[$e(u)=0$])
    place(top+left,dx:stop + 12pt,dy:4pt,text(fill:sea)[Earlier zero interval])
    for q in (0.45,0.460135,500/1049,0.50) {
      place(top+left,dx:x(q),dy:23pt,line(angle:90deg,length:14pt,stroke:0.6pt+ink))
    }
    place(top+left,dx:u - 4.5pt,dy:25.5pt,circle(radius:4.5pt,fill:sea,stroke:1pt+white))
    place(top+left,dy:42pt,[0.45])
    place(top+left,dx:start - 20pt,dy:42pt,[0.460135])
    place(top+left,dx:u - 3pt,dy:41pt,[$u$])
    place(top+left,dx:stop - 20pt,dy:42pt,[500/1049])
    place(top+right,dy:42pt,[0.50])
  })
}
#block(above:0pt,below:14pt,text(font:"Lato",weight:"bold",size:22pt,fill:ink,hyphenate:false)[The first zero lies below 0.47 in the\ supersymmetric Kitaev chain])
#sans[*Brett Kuprel*] #h(1fr) #small[Stanford University]
#v(1pt)
#small[Research note   /   30 December 2026 #h(1fr) #link("https://openquantumproblems.com/p/B28")[Open Quantum Problems B28]]
#v(6pt)
#lead[Abstract.] We prove that the limiting ground energy per site of the periodic interacting Kitaev chain vanishes at a rational coupling strictly below $0.47$. A single series of amplitudes gives trial states for all lengths. We obtain it by solving a nonlinear equation that cancels the action of the charge in the interior of each word. Lean checks the finite matrix estimates and the passage to the limit.

#key[
  #lead[Theorem.] Let $E_N (alpha)$ be the ground energy on $N$ sites, let $e(alpha)=lim_(N->infinity) (E_N (alpha))/N$ and let $p$ be the first zero of $e$ on $[0,1/2]$. Put $u=50000/106383$. Then
  $ 0.460135 < p <= u = 47/100 - 1/10638300 < 0.47. $
  For every $N>=3$ we have $0<E_N (u)<0.665$, and $e(u)=0$.
]

The earlier finite trial [4] gave $e(u)<1.95 dot 10^(-22)$. A small positive density would have satisfied that inequality. Here we bound the total energy uniformly as $N$ grows. This proves an exact zero and meets the quantitative target in B28.
#diagram()
#small[Figure 1. The first zero lies in the gold interval, excluding its left endpoint and including $u$. The green dot marks the new zero. The green bar shows the earlier zero interval [4]. The gray segment is unresolved.]

#sub[Scope]
The estimate $p<=u$ follows from just one zero. Whether the entire zero set equals $[p,1/2]$ remains open. We make no new spectral gap claim. Section 8 distinguishes the finite periodic rings from a family of signed cuts, for which we also prove the sign at every length.
#note[Read the #code(direct)[periodic theorem], #code(bracket)[two-sided bound] and #code(one)[all-length cut theorem] in Lean. Section 9 gives the verification steps, a second calculation, references and the AI-use statement.]

#pagebreak()
= 1   Periodic rings and binary words

For $N>=3$ take Majoranas $b_i=P_i X_i$, $c_i=P_i Y_i$ with $P_i=product_(j<i) Z_j$ and $P_0=I$. We use Pauli matrices $X_i,Y_i,Z_i$ and site labels $0,dots,N-1$. The bond index $i+1$ in the #code("Kitaev/Model.lean")[periodic model] is taken modulo $N$ [1, 2]. Its supercharge and Hamiltonian are
$ R_N = sum_i ((1-alpha)b_i + upright(i) alpha b_i b_(i+1) c_i), quad H_N = 1/2 R_N^2 . $
Here $upright(i)^2=-1$. In the word basis this gives
$ R_N = (1-alpha) sum_(i=0)^(N-1)P_i X_i + alpha sum_(i=1)^(N-1)P_(i-1) X_i + alpha X_0 Z_(N-1). $
For each $alpha$ the ground energy $E_N$ is the least eigenvalue of $H_N$. The limit defining $e$ exists and is continuous on the coupling interval [3]. The #code("Kitaev/SpinEstimate.lean")[finite-size estimate] $abs(E_N (alpha)-N e(alpha))<=sqrt(2)alpha$ will give the stated upper bound on total energy as soon as we know $e(u)=0$.

#sub[Opening one bond]
Put $epsilon=1/u-2=0.12766$. Conjugate first by the product of all $X_i$, then by the product of the $Z_i$ at odd sites. After division by $u$ the charge flips bit $i$ in a word $z$ with coefficient
$ (-1)^(sum_(j<i) z_j) (epsilon+2z_(i-1)). $
Let $Q$ have the same rule with $z_(-1)=0$ and let $Q^+$ use $z_(-1)=1$. Both act at each length and kill the empty word $lambda$. The periodic rule differs from $Q$ by $X_0 (I-Z_(N-1))$, of norm two. If $norm(Q Psi_N)<=C norm(Psi_N)$ with fixed $C$ and $Psi_N != 0$, then
$ 0 <= E_N (u) <= u^2/2 (C+2)^2, $
which suffices after division by $N$.

#sub[The state as a sum over decompositions]
Use $x,y$ for the one-bit words $0,1$. In products of series we sum over all splits of a word, with $lambda$ as the unit. For a series $W$ supported on words with an even number of ones set
$ A=x+y W y, quad Psi=sum_(j>=0) A^j . $
Each coefficient is a finite sum. For example, $y y y y$ contributes $W_lambda^2+W_(y y)$ from its two possible decompositions. A word starting with $x$ must begin with that one-letter block. Thus the Euclidean norm of the length-$N$ component $Psi_N$ is nondecreasing, starting at one. It remains to make $Q Psi$ an expression supported at the two ends.

#pagebreak()
= 2   The equation that cancels the interior

Write $L_f,R_f$ for prepending and appending $f$. Stars denote transposes in the unweighted word basis. Let $P$ keep $lambda$ and the words ending in $y$. For a series $W$ define
$ b_W=sum_(k>=0)(L_x^*)^k W, quad c_W=2 P W + epsilon sum_(k>=0)(R_x^*)^k W . $
These sums remove runs of zeros. For brevity let $b=b_W$, $c=c_W$. We seek an even series with $W_lambda=epsilon/2$ and
#key[
  $ G(W) = & Q^+ W + R_y^* c - 2 W y - epsilon L_y^* b \
  &+ epsilon W y b - c y W - 2 W y x W = 0 . $
]

#sub[Derivation]
If $U$ is even, the flip rule gives
$ Q(U V)=(Q U)V+U(Q V)+2(P_1 U)(X V). $
Here $P_1$ keeps the nonempty words ending in $y$, while $X$ toggles the first bit and kills $lambda$. The last term occurs when the predecessor of the first bit of $V$ comes from $U$. Apply the identity to $Psi=lambda+A Psi$ and use $X Psi=(y+x W y)Psi$. Collecting the terms gives $Q Psi=Psi F Psi$ with
$ F= &epsilon y + epsilon x W y - y(Q^+ W)y - y (epsilon W+2P W)x \
  &+ 2 y W y y + 2y W y x W y. $
Set $B_0=-epsilon b y$ and $C_0=-y c$. Removing one zero from each run gives
$ (lambda-x)b &= b_lambda lambda+y L_y^* b-x W, \
 c(lambda-x)&=c_lambda lambda+(R_y^* c)y-(epsilon W+2P W)x . $
Use $c_lambda-epsilon b_lambda=2W_lambda$ to obtain
$ F-(lambda-A) B_0 + C_0(lambda-A) = (epsilon-2W_lambda)y-y G(W)y. $
The right side vanishes for a solution. Multiplying on both sides by $Psi$ yields $Q Psi=B_0 Psi-Psi C_0$.

#sub[The energy bound]
Concatenation at a fixed split is a tensor product. Monotonicity of $norm(Psi_N)$ therefore permits $C=sum_(j>=0)(norm((B_0)_j)+norm((C_0)_j))$ in Section 1. The weighted estimate on the next page makes this sum finite. This proves that an exact solution suffices at all lengths.

#pagebreak()
= 3   From a finite series model to a residual bound

Give the real word series the Hilbert norm
$ norm(v)_r^2=sum_(n>=0)r^(2n) norm(v_n)^2, quad r>1. $
The shifts stripping one letter have norm at most $1/r$. The sums in Section 2 are therefore bounded operators. By Cauchy–Schwarz, $sum_n norm(v_n)<= (1-r^(-2))^(-1/2) norm(v)_r$. A solution of finite norm at any such radius gives the desired end estimate.

#sub[Starting series]
We specify $W_*$ by an initial vector, two transitions $T_x,T_y$ and an output functional on a 635-dimensional real space. For a word $w$ the coefficient is the output after reading its successive letters. A parity symmetry forces the odd coefficients to vanish. The empty coefficient is exactly $epsilon/2$. The entries in the supplied arrays are read as exact dyadic values. Lean verifies the symmetry, normalization and a contraction that gives a margin of convergence at $r=1.0125$.

#sub[Charging the error to a quadratic form]
The expression $G(W_*)$ itself has a finite representation. There are four copies of the state space plus two scalar coordinates for delayed letters, hence $4 dot 635+2=2542$ coordinates. Write $z_0$ for the initial state, $S_x,S_y$ for the new transitions and $f$ for the output. We verify a quadratic form $X$ satisfying, for every $z$,
$ f(z)^2+r^2(X(S_x z)+X(S_y z))<=X(z), quad X(z_0)<=R_0^2. $
Sum this inequality down the binary tree of words. Internal contributions cancel. Stability controls the last level as the depth grows. This bounds the sum over all words, including those longer than any word examined during the search.
#key[
  #lead[Residual estimate.] The #proof("stock/InsetStrictStoreComplete")[checked bound] at $r=1.0125$ is
  $ norm(G(W_*))_r <= R_0 = 5.938 dot 10^(-9) < R = 5.94 dot 10^(-9). $
]
The search only has to produce the series and a candidate quadratic form. The depth estimate follows from the local inequality. The remaining question is whether this small residual lies in a range where Newton iteration converges. Sections 4–7 answer it with explicit bounds.

#note[Source map. See the #proof("stock/InsetStrictPoint")[starting series], the #proof("stock/InsetStrictStoreModel")[residual coordinates] and the #proof("stock/InsetStrictStoreComplete")[final test]. The #code("extensions/renewal/renewal.pdf")[renewal argument] gives the derivation with a different initial example.]

#pagebreak()
= 4   Controlling the linearized equation

Write $A_* = G'(W_*)$. Corrections are even series with empty coefficient zero, and their images are odd. We need solutions of $h+A_* v=0$ for odd data $h$. We first solve square finite systems. Restrict the unknown $v$ to words of length below $(j+1)^2$ and require the projection of $Phi(h+A_* v)$ onto the same correction space to vanish. Here $Phi$ is a symmetric multiplier in the weighted inner product. The residual itself can have longer words.

#sub[An estimate independent of the cutoff]
At each of two radii a simpler 83-state series gives an auxiliary derivative. Put $x=norm(v)_r$ and $k=norm(Phi v)_r$. The finite estimates in Section 5 give $w,y$ with
$ norm(w-A_* v)_r<=K x, quad Phi v=U y, \
 g x^2 <= ⟨Phi v,w⟩_r - eta ⟨Phi v,y⟩_r , quad m I <= U <= P I. $
Here $U$ is a positive metric. Thus $⟨Phi v,y⟩_r >= k^2/P$. The tested equations give $⟨Phi v, A_* v⟩_r = - ⟨Phi v,h⟩_r$. Combining the estimates yields
$ g x^2+eta k^2/P <= k (norm(h)_r+K x). $
If $k=0$ then $v=0$. Otherwise completing the square gives $x<=L norm(h)_r$ whenever $(1/L+K)^2<=4 eta g/P$.
#divisions((1.4fr,1fr,1fr,1fr,1fr,1fr),
  lab[Radius],lab[$m$],lab[$P$],lab[$g$],lab[$K$],lab[Bound $L$],
  [$1.01175$],[$0.428$],[$1.532$],[$0.009 m$],[$0.00041$],[$880$],
  [$1.0125$],[$0.439375$],[$1.494$],[$0.009 m$],[$0.00041$],[$660$])
#small[Table 1. Both rows use $eta=0.00068$ and have zero overlap error. All terminating decimals are exact.]

#sub[Existence on the full space]
The zero-data bound makes each finite system injective, hence surjective. At the outer radius a separate odd estimate gives $g norm(z)_r^2 <= norm(Phi z)_r^2$ on finite odd inputs. To pass to the limit, use a length cutoff that grows with the test space. The commutator bound for $Phi$ makes the cutoff residual bounded with small tested image. Specifically, the cutoff on words of length $n$ is $max(0,1-n/(j+1)^2)$. The norm bound for its commutator with $Phi$ decays like $(j+1)^(-2)$, while the residual bound grows at most linearly in $j+1$. A second cutoff, fixed while taking a coordinatewise subsequence, forces each limiting residual coefficient to vanish. The norm bound survives the limit.
#note[See the #proof("conclusion/InsetDirectSolve")[outer solve] and #code("extensions/window/InsetWindow.lean")[interpolation]. The expanded modules `InsetSection`, `InsetPasses` and `InsetForms` give the finite systems and the two cutoff arguments.]

#pagebreak()
= 5   The finite estimates behind Table 1

The most expensive step is verifying the inequality in Section 4 for arbitrary finite input. A state at the left of a word records a prefix and a state at the right records a suffix. The matrices of the multiplier and metric describe what happens as these states change when a letter is read. The estimates also account for the splits at which the two ends meet.

#sub[Two separate products]
A direct product of both enlarged state spaces would require a large quadratic form. The #proof("bridge/InsetBridgeSplit")[decomposition] pairs the even part of one end with the metric at the other end. It treats the remaining product separately. Each calculation then enlarges only one of the two state spaces.
#divisions((1.8fr,1.2fr,1.2fr,1.5fr),
  lab[Enlarged end],lab[Left states],lab[Right states],lab[Product size],
  [Left],[$270$],[$38$],[10,260],
  [Right],[$26$],[$278$],[7,228])
#small[Table 2. The smaller bases have 26 and 38 states. The same sizes apply at both radii.]

The local quadratic inequalities telescope when summed over words. What remains is a form on the boundary coordinates. The boundary test uses 525 coordinates. The #proof("line/InsetLineEstimate")[assembly theorem] combines the four storage tests and the boundary inequality at every depth. The #proof("conclusion/InsetWaveEndpoints")[realization identities] connect the supplied finite models to the operators in this theorem. The odd lower estimate at the outer radius follows directly from the multiplier.

#sub[Returning to the starting series]
The residual uses $W_*$, while the two auxiliary series were chosen for the derivative tests. For each radius the #proof("change/InsetStrictGainPoint")[change calculation] bounds one end by $0.000205$ and the other by the same amount. Adding the two gives the value $K=0.000410$ used for the actual derivative at $W_*$. This step lets the inverse test and the residual test refer to exactly the same series.

#sub[What has to be trusted]
The finite inputs include proposed factors and changes of coordinates. Integer inequalities verify their errors. For example, a proposed Gram factor $F$ for a symmetric matrix $D$ gives a positive semidefinite contribution $F F^top$. A bound on the remainder $D-F F^top$ is still needed before drawing a lower-bound conclusion. The proof includes these error terms. Neither the search program nor a floating-point eigensolver supplies a Lean axiom.
#note[The #code("extensions/below/README.md")[proof guide] links the witnesses, table generators and matching theorems. The #proof("change/InsetStrictBudget")[scalar checks] follow the form tests and can be repeated separately.]

#pagebreak()
= 6   A convergent correction scheme

Write the quadratic part of $G$ as $N(W,W)$ where
$ N(v,w)=epsilon v y b_w - c_v y w - 2 v y x w. $
At the $j$th step solve $G(W_j)+G'(W_j)v_j=0$ and put $W_(j+1)=W_j+v_j$, starting at $W_0=W_*$. The residual at the next step is exactly $N(v_j,v_j)$. The radius decreases to leave room for the convolution of the two corrections.

#sub[Product estimates]
For $a=1.01175<=r<t<=1.0125=b$ put $d=(1-(r/t)^2)^(-1/2)$. For even corrections with zero empty coefficient the #code("extensions/joint/InsetJointProducts.lean")[split estimates] give, with $B=2.415$,
$ max(norm(N(v,w))_r,norm(N(w,v))_r) &<= B d norm(v)_t norm(w)_r, \
 norm(N(v,v))_r &<= 0.613 B d norm(v)_t^2. $
The improvement in the second line uses the restrictions on allowed splits from parity. The estimates include all runs of consecutive zero bits in the two stripping operators.

#sub[Interpolation and the cost of changing radius]
Take $r_j=a+(b-a)3^(-j)$ and $s_j=32 dot 1.733^j$. For $i<=j$ the loss $d$ from $t=r_i$ to $r=r_(j+1)$ is at most $s_i$, and at most $0.867 s_i$ if $i<j$. Indeed $r_i-r_(j+1)$ is at least $0.0005 dot 3^(-i)$, with a factor of $4/3$ in the second case. Use $1.733^2>3$ and $b^2<32^2 dot 0.0005 dot 2 a$.

The outer solve has bound $L=660$. At radius $r_(j+1)$, interpolation of the solution operator at $W_*$ gives bound $M f_j$ with $M=880$. The #code("extensions/window/InsetWindow.lean")[annulus argument] applies the three-lines estimate to finite sums of solutions, then passes to the limit. Since $L/M=3/4$, we may take $f_0=11/12$, $f_1=35/36$ and $f_j=1$ thereafter.
#key[
  #lead[First step.] We need $M B s_0 norm(v_0)_b <= 0.268$. The residual bound gives
  $ 32 M L B R=32 dot 880 dot 660 dot 2.415 dot 5.94 dot 10^(-9)=0.26661229056 . $
]
The bound at the smaller radius controls the later updates to the derivative. If we also used it for the very first step, the initial scalar estimate would increase by $880/660=4/3$ to $0.35548305408$. That value exceeds our allowance of $0.268$. The sharper solve on the outer circle is essential to this particular induction.

#pagebreak()
= 7   Controlling every later step

Choose positive bounds $x_j$ for $M B s_j norm(v_j)_(r_j)$. We account separately for the newest correction and all earlier ones. Set
$ ell_j=2(x_j + 0.867 sum_(i<j) x_i). $
On the next space the change from $G'(W_*)$ to $G'(W_(j+1))$ has norm at most $ell_j/M$. Indeed, each correction contributes two mixed products, one in each order. Apply the first estimate of Section 6 and use the factor $0.867$ for every earlier correction.

#sub[An induction on the scalar bounds]
The Neumann series for the change of derivative costs a factor $1/(1-f_j ell_j)$. Using the second estimate of Section 6 for the new residual and $1.733 dot 0.613<1.063$, the next bound follows whenever
$ 1-f_j ell_j > 0, quad 1.063 f_j x_j^2 <= (1-f_j ell_j)x_(j+1). $
The following choices have enough slack.
#divisions((1.3fr,1.1fr,1.1fr,1.1fr,1.1fr,1.1fr,1.2fr),
  lab[Step $j$], lab[0], lab[1], lab[2], lab[3], lab[4], lab[5],
  [$x_j$],[$0.268$],[$0.1376$],[$0.0698$],[$0.033$],[$0.0106$],[$0.0013$])
For $j>=5$ set $x_(j+1)=x_j/2$. Direct rational arithmetic checks steps 0 through 4. The whole sum, including the geometric tail, is $0.5216$. Thus on the tail
$ 1-ell_j >= 1-2(0.0013+0.867 dot 0.5216)>0.06. $
Since $1.063 dot 0.0013<0.06/2$, every subsequent transition holds as well.

#sub[Passage to a solution]
The corrections converge absolutely in the norm at radius $a>1$. They preserve parity and the empty coefficient. To pass to the equation, one can take limits at each word. The charge acts within each length. Stripping runs is continuous on this weighted space, and each concatenation coefficient is a finite sum. The residuals tend to zero by the quadratic estimate. Thus the limit $W$ satisfies $G(W)=0$ and has the summability required in Section 2.
#key[
  The trial states have uniformly bounded total energy, so $e(u)=0$. Since $u$ belongs to the zero set, its minimum satisfies $p<=u<0.47$.
]
#note[Read the #code("extensions/window/InsetWindowSteps.lean")[scalar induction] and the #code("extensions/window/InsetWindowSequence.lean")[Newton argument]. The #code("extensions/below/quick.py")[short arithmetic checker] verifies the inequalities in Sections 4, 6 and 7 with exact fractions.]

#pagebreak()
= 8   Consequences for rings and cuts

#sub[The least zero in the original model]
The #code(direct)[periodic theorem] uses a sequence $F_n$ of attained spectral lower bounds of $H_(n+3)(alpha)$. For each $n$ the predicate requires both $H_(n+3)-F_n I$ positive semidefinite and a nonzero eigenvector of eigenvalue $F_n$. Since the ground energy exists and is unique as a number, the condition
$ exists (F_n)_(n>=0), quad F_n="min spec" H_(n+3)(alpha) quad "and" quad lim_(n->infinity) F_n/(n+3)=0 $
is equivalent to $e(alpha)=0$. A zero exists by Section 7, and the zero set is compact. The #code("extensions/rise/RiseTotal.lean")[fifteen-site lower bound] of [4] gives strict positivity on $[0,0.460135]$. Together these facts give the two-sided bound on page 1.

At every finite size the #code("Kitaev/FiniteEnergy.lean")[strict positivity theorem] applies at $u in (0,1/2)$. The estimate from Section 1 now supplies the other inequality,
$ 0<E_N (u)<=sqrt(2)u<0.665 quad (N>=3). $
In particular the per-site energy is less than $0.665/N$.

#sub[An all-length statement for a different finite matrix]
For the signed cut with $n$ free bits and $n+1$ sites, let $D_0=(epsilon-1)$ and $T_0=1$. Write $I$ for the identity on the preceding space. The #code("Kitaev/Cut/Cube.lean")[recursion] is
$ D_(n+1)=mat(D_n,epsilon I; epsilon I,-D_n-2T_n), quad T_(n+1)=mat(0,I;I,0). $
Its signed ground eigenvalue is the eigenvalue of $D_n$ on a nonnegative unit ground vector of $D_n^2$. By the #code("Kitaev/Cut/Criterion.lean")[sign criterion], $e(u)=0$ and $epsilon>0$ imply that this eigenvalue is negative and $det D_n != 0$ at every $n$. This includes $n=502$ and every larger cut.

For each $n$, let $z_n$ denote the largest positive root of the polynomial $det D_n$ in $epsilon$. The #code("Kitaev/Cut/Extremes.lean")[extreme-root theorem] gives $0.12766<=lim_n z_n<z_n$ for every $n$. Controlling the largest roots leaves the smallest positive roots as a separate question. Equality of their two limits would prove that the zero set is an interval. This is the #code("Kitaev/Cut/Transitions.lean")[remaining transition question]. The cut-size parameter $n$ does not enter the convergence estimates of Sections 3–7.
#note[Lean names include `Theory.B28.quantitative`, `Theory.B28.finite_ring` and, under `Theory.KitaevCut.Inset.StrictPoint`, `bracket`, `from_503_sites` and `root_bounds`.]

#pagebreak()
= 9   Verification and references

The #link(home + "/releases/tag/v1.8.0")[versioned release] contains the Lean proof, certificate data, short checks and this note. The #code("extensions/below/README.md")[proof guide] gives the complete commands. From the repository root on Linux with Python 3.11 or newer, start with
#block(width:100%,inset:9pt,fill:rgb("#f0f4f6"))[
  #raw("sha256sum --check --quiet verification/sources.sha256")#linebreak()
  #raw("python3 -B extensions/below/quick.py")#linebreak()
  #raw("python3 -B extensions/below/check.py --sources-only")
]
These commands check file integrity, the final scalar inequalities given the analytic bounds and the expansion of the 3,101 modules in the certificate. The full proof requires Lean 4.38.0-rc2, the pinned Mathlib, NumPy and python-flint. After the library build, run
#block(width:100%,inset:9pt,fill:rgb("#f0f4f6"))[
  #raw("nice -n 19 lake env python3 -B extensions/below/check.py --jobs 1")
]
The full verifier regenerates 872 binary inputs, checks their hashes, builds the Lean modules and replays them in the kernel. Allow substantial memory, disk space and CPU time. The #code("extensions/below/records/axioms.txt")[axiom reports] for the concluding theorems list only propositional extensionality, classical choice and the quotient axiom. The #code("extensions/below/records/replay.log")[short replay record] covers the three concluding modules. The two-sided statement additionally uses the lower certificates and the option `--bracket`.

#sub[Second calculation without Lean]
The #code("extensions/strict/README.md")[numerical verifier] uses the same 635-state series with radii $1.0125$ and $1.01325$ and auxiliary dimensions 45 and 40. Its #code("extensions/strict/strict.pdf")[proof] and #code("extensions/strict/verification.log")[run log] give a separate check of the zero at $u$. The two small tests check word identities and matrix assembly. The full numerical proof requires all three parts of the verifier. Its constants differ from those in Table 1.

#sub[References]
#small[
  [1] U. Miura, K. Shimomura and K. Totsuka. Interacting Kitaev chain with $cal(N)=1$ supersymmetry. #link("https://doi.org/10.1103/PhysRevB.109.085141")[Physical Review B 109, 085141 (2024)].#parbreak()
  [2] U. Miura and K. Totsuka. Emergent spacetime supersymmetry in an interacting Kitaev chain with explicit supersymmetry. #link("https://doi.org/10.1103/PhysRevB.111.075136")[Physical Review B 111, 075136 (2025)].#parbreak()
  [3] B. Kuprel. #code("output/pdf/kitaev-bound.pdf")[Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain]. Preprint, December 2026.#parbreak()
  [4] B. Kuprel. #code("output/pdf/B28-lean.pdf")[Lean-verified bounds for supersymmetry restoration in the interacting Kitaev chain]. Research note, version 1.7.0, December 2026.
]
#note[Authorship and AI use. Brett Kuprel directed the project. OpenAI Codex (GPT-6) assisted with the proofs, computations, verification, Lean formalization, writing and submission. The original preprint records earlier contributions by Codex and Anthropic Claude. This note has not been peer reviewed.]

