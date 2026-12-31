#set document(date: none, title: "Strict bounds on the first zero in the supersymmetric Kitaev chain", author: "Brett Kuprel", keywords: ("B28", "Supersymmetry", "Kitaev chain"))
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
#let code(file, label) = link(home + "/blob/1f185c4b513954ff947feb91cd63981cf2614669/" + file, label)
#let proof(file, label) = code("extensions/certified/proof/" + file + ".lean", label)
#let direct = "extensions/neighborhood/OpenBracket43.lean"
#let bracket = "extensions/certified/InsetWindowBracket.lean"
#let one = "extensions/certified/proof/conclusion/InsetWaveResult.lean"
#let diagram() = {
  set text(font:"Lato", size:9.4pt)
  block(width: 100%, height: 73pt, above: 8pt, below: 8pt, {
    let x(q) = (q - 0.45) / 0.05 * 100%
    let start = x(0.460135)
    let interval = x(500/1049)
    let stop = x(500/1031)
    let u = x(100000/212943)
    place(top+left,dy:27pt,rect(width:100%,height:6pt,fill:rgb("#dee6e9")))
    place(top+left,dy:27pt,rect(width:start,height:6pt,fill:ink))
    place(top+left,dx:start,dy:27pt,rect(width:u - start,height:6pt,fill:rgb("#dda453")))
    place(top+left,dx:interval,dy:27pt,rect(width:stop - interval,height:6pt,fill:rgb("#68b5ad")))
    place(top+left,dx:stop,dy:27pt,rect(width:100% - stop,height:6pt,fill:sea))
    place(top+left,dy:4pt,[Positive density])
    place(top+left,dx:start + 6pt,dy:4pt,text(fill:gold)[First zero])
    place(top+left,dx:u - 15pt,dy:4pt,text(fill:sea,weight:"bold")[$e(u)=0$])
    place(top+left,dx:interval + 6pt,dy:4pt,text(fill:sea)[Zero [4]])
    place(top+left,dx:stop + 15pt,dy:4pt,text(fill:sea)[Uniform gap [3]])
    for q in (0.45,0.460135,500/1049,500/1031,0.50) {
      place(top+left,dx:x(q),dy:23pt,line(angle:90deg,length:14pt,stroke:0.6pt+ink))
    }
    place(top+left,dx:u - 4.5pt,dy:25.5pt,circle(radius:4.5pt,fill:sea,stroke:1pt+white))
    place(top+left,dy:42pt,[0.45])
    place(top+left,dx:start - 20pt,dy:42pt,[0.460135])
    place(top+left,dx:u - 3pt,dy:41pt,[$u$])
    place(top+left,dx:interval - 20pt,dy:42pt,[500/1049])
    place(top+left,dx:stop - 20pt,dy:42pt,[500/1031])
    place(top+right,dy:42pt,[0.50])
  })
}

#block(above:0pt,below:14pt,text(font:"Lato",weight:"bold",size:22pt,fill:ink,hyphenate:false)[Strict bounds on the first zero in the\ supersymmetric Kitaev chain])
#sans[*Brett Kuprel*] #h(1fr) #small[Stanford University]
#v(1pt)
#small[Research note   /   31 December 2026 #h(1fr) #link("https://openquantumproblems.com/p/B28")[Open Quantum Problems B28]]
#v(6pt)
#lead[Abstract.] We locate the first zero of the limiting ground energy per site for the periodic interacting Kitaev chain. A nonlinear equation on binary words supplies trial states at every length. A perturbation argument gives an interval of zeros around a rational coupling. We also obtain a uniform estimate for the difference between the total ground energy of a ring and its bulk prediction. The proofs, including the finite matrix estimates, are checked in Lean.

#key[
  #lead[Theorem 1.] Let $E_N (alpha)$ be the ground energy on $N$ sites. Put $e(alpha)=lim_(N->infinity) frac(E_N (alpha),N)$ and let $p$ be the first zero of $e$ on $[0,1/2]$. With $u=100000/212943$,
  $ 0.460135 < p < u = 0.4696092381529329 dots < 0.46961. $
  The density vanishes on a neighborhood of $u$. At both $p$ and $u$,
  $ 0<E_N<0.152468363 quad (N>=4). $
  Thus $E_N/N<0.000303118018$ for all $N>=503$.
]
#diagram()
#small[Figure 1. The gold interval contains $p$ and excludes both endpoints. The dot marks $u$. Its neighborhood has no specified width. The density is zero from $500/1049$ onward [4]. A uniform spectral gap is known from $500/1031$ onward [3]. The gray section contains the earlier point [5].]

#sub[Which question is settled?]
The upper bound meets the quantitative target $p<0.47$ in B28. The earlier proof [5] gave $p<=50000/106383$. Neither bound assumes that the zero set is connected. Proving that $e$ vanishes everywhere on $[p,1/2]$ remains open.

#note[The #code(direct)[strict bracket] uses periodic ground energies. The #code("extensions/interference/CrossWindow.lean")[finite-ring estimate] includes 503 sites. Theorem 2 in Section 12 covers all couplings. Section 14 gives the verification steps and the AI-use statement.]
#pagebreak()

= 1   Periodic rings and binary words

For $N>=3$ take Majoranas $b_i=P_i X_i$, $c_i=P_i Y_i$ with $P_i=product_(j<i) Z_j$ and $P_0=I$. We use Pauli matrices $X_i,Y_i,Z_i$ and site labels $0,dots,N-1$. The bond index $i+1$ in the #code("Kitaev/Model.lean")[periodic model] is taken modulo $N$ [1, 2]. Its supercharge and Hamiltonian are
$ R_N = sum_i ((1-alpha)b_i + upright(i) alpha b_i b_(i+1) c_i), quad H_N = 1/2 R_N^2 . $
Here $upright(i)^2=-1$. In the word basis this gives
$ R_N = (1-alpha) sum_(i=0)^(N-1)P_i X_i + alpha sum_(i=1)^(N-1)P_(i-1) X_i + alpha X_0 Z_(N-1). $
For each $alpha$ the ground energy $E_N$ is the least eigenvalue of $H_N$. The limit defining $e$ exists and is continuous on the coupling interval [3]. Sections 10–13 give quantitative estimates for finite rings. We first construct one family of states whose total energy remains bounded as the length tends to infinity.

#sub[Opening one bond]
Put $epsilon=1/u-2=0.12943$. Conjugate first by the product of all $X_i$, then by the product of the $Z_i$ at odd sites. After division by $u$ the charge flips bit $i$ in a word $z$ with coefficient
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
$ b_W=sum_(k>=0) (L_x^*)^k W, quad c_W=2 P W + epsilon sum_(k>=0) (R_x^*)^k W . $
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
$ F-(lambda-A) B_0 + C_0 (lambda-A) = (epsilon-2W_lambda)y-y G(W)y. $
The right side vanishes for a solution. Multiplying on both sides by $Psi$ yields $Q Psi=B_0 Psi-Psi C_0$.

#sub[The energy bound]
Concatenation at a fixed split is a tensor product. Monotonicity of $norm(Psi_N)$ therefore permits $C=sum_(j>=0) (norm((B_0)_j)+norm((C_0)_j))$ in Section 1. The weighted estimate on the next page makes this sum finite. This proves that an exact solution suffices at all lengths.
#pagebreak()

= 3   From a finite series model to a residual bound

Give the real word series the Hilbert norm
$ norm(v)_r^2=sum_(n>=0)r^(2n) norm(v_n)^2, quad r>1. $
The shifts stripping one letter have norm at most $1/r$. The sums in Section 2 are therefore bounded operators. By Cauchy–Schwarz, $sum_n norm(v_n)<= (1-r^(-2))^(-1/2) norm(v)_r$. A solution of finite norm at any such radius gives the desired end estimate.

#sub[Starting series]
We specify $W_*$ by an initial vector, two transitions $T_x,T_y$ and an output functional on a 1,115-dimensional real space. For a word $w$ the coefficient is the output after reading its successive letters. A parity symmetry forces the odd coefficients to vanish. The empty coefficient is exactly $epsilon/2$. Before normalization of the initial row, the supplied arrays have common denominator $2^84$. Lean verifies the symmetry, normalization and a contraction that gives a margin of convergence at $r=1.0125$.

#sub[Charging the error to a quadratic form]
The expression $G(W_*)$ itself has a finite representation. There are four copies of the state space plus two scalar coordinates for delayed letters, hence $4 dot 1115+2=4462$ coordinates. Write $z_0$ for the initial state, $S_x,S_y$ for the new transitions and $f$ for the output. We verify a quadratic form $X$ satisfying, for every $z$,
$ f(z)^2+r^2 (X(S_x z)+X(S_y z))<=X(z), quad X(z_0)<=R_0^2. $
Sum this inequality down the binary tree of words. Internal contributions cancel. Stability controls the last level as the depth grows. This bounds the sum over all words, including those longer than any word examined during the search.
#key[
  #lead[Residual estimate.] The #code("extensions/storage/InsetStoreComplete.lean")[checked bound] at $r=1.0125$ is
  $ norm(G(W_*))_r <= R_0 = 4.562 dot 10^(-9). $
]
The search only has to produce the series and a candidate quadratic form. The depth estimate follows from the local inequality. The remaining question is whether this small residual lies in a range where Newton iteration converges. Sections 4–7 answer it with explicit bounds.

#note[See the #code("extensions/guard/InsetGuardPoint.lean")[starting series], #code("extensions/storage/InsetStoreModel.lean")[residual coordinates], #code("extensions/storage/InsetStoreComplete.lean")[all-length test] and #proof("change/InsetRows43")[bounds at the two radii]. The computation uses five block rows and fifteen blocks on or above the diagonal.]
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
  [$1.01175$],[$0.428$],[$1.532$],[$0.00432 m$],[$0.000226$],[$1020$],
  [$1.0125$],[$0.439375$],[$1.494$],[$0.00565 m$],[$0.000334$],[$744$])
#small[Table 1. The two values of $eta$ are 0.000302 and 0.000425 in order. Both overlap errors vanish. Terminating decimals in inequalities denote exact rationals.]

#sub[Existence on the full space]
The zero-data bound makes each finite system injective, hence surjective. At the outer radius a separate odd estimate gives $g norm(z)_r^2 <= norm(Phi z)_r^2$ on finite odd inputs. To pass to the limit, use a length cutoff that grows with the test space. The commutator bound for $Phi$ makes the cutoff residual bounded with small tested image. Specifically, the cutoff on words of length $n$ is $max(0,1-n/(j+1)^2)$. The norm bound for its commutator with $Phi$ decays like $(j+1)^(-2)$, while the residual bound grows at most linearly in $j+1$. A second cutoff, fixed while taking a coordinatewise subsequence, forces each limiting residual coefficient to vanish. The norm bound survives the limit.
#note[See the #proof("conclusion/InsetExactResult")[outer solve] and #code("extensions/window/InsetWindow.lean")[interpolation]. The expanded modules `InsetSection`, `InsetPasses` and `InsetForms` give the finite systems and the two cutoff arguments.]
#pagebreak()
= 5   Two products of quadratic forms

A finite calculation gives the constants in Section 4 even for arbitrarily long inputs. At each word a left state reads a prefix and a right state reads a suffix. Each state evolves by two linear maps. The verification compares the cost at a parent with the costs at its two children.

#sub[An inequality on the binary tree]
Let $A$ map common input variables to the state at a word, and let $A_0,A_1$ map them to the states at its two children. The local test for symmetric matrices $K,D$ is
$ A^top (K-D) A + A_0^top D A_0 + A_1^top D A_1 ≽ 0. $
For a second test at the other end, write $H,F$ for the two matrices. Put $b_(K,H) (X)="tr"(X^top K X H)$. For positive semidefinite $S,T$, factoring both as squares gives $b_(S,T) (X)>=0$. Applying this fact to the two tests gives an inequality for a matrix of states $X_w$.

Sum over all words. The contributions at a child cancel the corresponding terms at its parent. For finite support there is no contribution beyond the last level. With $x=X_lambda$, $y=X_0$ and $z=X_1$ the result is
$ sum_w b_(K,H) (X_w) >= b_(K,F) (x)+b_(D,H-F) (x)+b_(D,F) (y)+b_(D,F) (z). $
Both child terms are needed because each test contains two child maps.

#sub[The common coordinates]
The first product uses 270 left and 38 right states. The second uses 26 left and 278 right states with the word read in reverse. Its weight is 0.30637 at the first radius and 0.29743 at the second. The products share three $26 times 38$ matrices at the middle. Parity, the empty coefficient and the transition equations determine their 2,964 entries from 525 specified coordinates. Lean checks each reconstruction identity after clearing denominators, then checks the remaining form on those coordinates.

The #code("extensions/gains/InsetGainComplete.lean")[change of model] from the short series to the starting series costs at most
$ K_a=0.000110+0.000116, quad K_b=0.000164+0.000170. $
The two summands bound the two ends. This is the error $K$ of Table 1.

#note[The #proof("conclusion/InsetWaveEndpoints")[endpoint identities] assemble the two products. See the #code("extensions/certified/sources.json")[source list] for the modules InsetSplice, InsetLineSplit, InsetLineTest and InsetLineEstimate.]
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

The outer solve has bound $L=744$. At radius $r_(j+1)$, interpolation of the solution operator at $W_*$ gives bound $M f_j$ with $M=1020$. The #code("extensions/window/InsetWindow.lean")[annulus argument] applies the three-lines estimate to finite sums of solutions, then passes to the limit. Since $L/M<=3/4$, we may take $f_0=11/12$, $f_1=35/36$ and $f_j=1$ thereafter.
#key[
  #lead[First step.] We need $M B s_0 norm(v_0)_b <= 0.268$. The residual bound gives
  $ 32 M L B R_0=32 dot 1020 dot 744 dot 2.415 dot 4.562 dot 10^(-9)=0.2675441760768 . $
]
The bound at the smaller radius controls the later updates to the derivative. If we also used it for the very first step, the initial scalar estimate would increase by a factor of $1020/744$ to more than $0.366$. That value exceeds our allowance of $0.268$. The sharper solve on the outer circle is essential to this particular induction.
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
  The trial states have uniformly bounded total energy, so $e(u)=0$. Since $u$ belongs to the zero set, its minimum satisfies $p<=u<0.46961$.
]
#note[Read the #code("extensions/window/InsetWindowSteps.lean")[scalar induction] and the #code("extensions/window/InsetWindowSequence.lean")[Newton argument]. The #code("extensions/certified/quick.py")[short arithmetic checker] verifies the inequalities in Sections 4, 6 and 7 with exact fractions.]
#pagebreak()

= 8   A neighborhood of zeros

Put $epsilon_t=epsilon+t$ and $V_t=W_*+t lambda/2$. The perturbed seed has even parity and the right empty coefficient. We show that the same inverse bounds and the same induction work for all sufficiently small $abs(t)$. Write $G_z,Q_z^+$ for the equation and charge at parameter $z$.

#sub[Small changes in the bounded terms]
The strict contraction of the finite representation persists at a slightly larger radius. On shrinking that radius back to $b$ we can multiply the degree-$n$ component by $sqrt(n)$ at bounded cost. Thus applying the charge still gives a finite norm at $b$. By the formula of Section 2,
$ G_(epsilon_t) (V_t) = G_epsilon (W_*)+sum_(i=1)^3 t^i C_i, quad norm(C_i)_b<infinity . $
Use $R(t)=R_0+sum_(i=1)^3 abs(t)^i norm(C_i)_b$ for the residual. At each $r=a,b$, the change in $G'_z (V)-Q_z^+$ is a polynomial of degree at most two in $t$, with zero constant term. Its coefficients are bounded operators by the excess in radius. Write $d_r (t)$ for the resulting continuous bound with $d_r (0)=0$.

#sub[The change in the charge]
Let $Delta=Q_1^+-Q_0^+$. On finitely supported even corrections the estimate needed is
$ abs(⟨Phi v,Delta v⟩_r)<=C_r norm(v)_r^2. $
In the rescaled coordinates of Section 5, a flip in a retained middle carries the sign of the output left column. Interchange the input and output indices in the symmetric table. The left columns have opposite parity, and the middle pairing stays fixed by symmetry of the flip. Thus the terms cancel. An empty middle admits no flip. The predecessor contribution drops out of $Delta$. Only end series remain. Their component norms are summable even after the charge acts, by the excess in radius and Cauchy–Schwarz. The resulting concatenations and their adjoints are bounded.

#sub[Preserving the inverse estimates]
In Section 4 replace $w$ by $w+t Delta v$ and keep $y$ fixed. The odd estimate still holds, and the even estimate now uses $K+d_r (t)$ and $g-C_r abs(t)$. Both tests
$ (1/L+K+d_r (t))^2 < 4 eta (g-C_r abs(t))/P $
are strict at zero. So is $32 M L_b B R(t)<0.268$, with $L_b=744$. The product estimates are uniform on $0.08<epsilon_t<0.13$. By continuity and Sections 6–7 we obtain solutions near zero. Since $t=1/alpha-2-epsilon$, some $delta>0$ has $e=0$ on $[u-delta,u+delta]$. Hence $p<=u-delta<u$.
#note[The #code("extensions/neighborhood/InsetOpen43.lean")[neighborhood theorem] is qualitative. It gives no numerical lower bound for $delta$.]
#pagebreak()

= 9   Consequences for rings and cuts

#sub[The least zero in the original model]
The #code(direct)[periodic theorem] uses a sequence $F_n$ of attained spectral lower bounds of $H_(n+3) (alpha)$. For each $n$ the predicate requires both $H_(n+3)-F_n I$ positive semidefinite and a nonzero eigenvector of eigenvalue $F_n$. Since the ground energy exists and is unique as a number, the condition
$ exists (F_n)_(n>=0), quad F_n="min spec" H_(n+3) (alpha) quad "and" quad lim_(n->infinity) F_n/(n+3)=0 $
is equivalent to $e(alpha)=0$. A zero exists by Section 7, and the zero set is compact. The #code("extensions/rise/RiseTotal.lean")[fifteen-site lower bound] of [4] gives strict positivity on $[0,0.460135]$. With Section 8 these facts give the two-sided bound on page 1. The #code("extensions/results/B28Bounds.lean")[earlier estimates] also give $p>0.460135+2 dot 10^(-28)$ and $e=0$ throughout $[500/1049,1/2]$.

For any $0<alpha<1/2$ the #code("Kitaev/FiniteEnergy.lean")[finite-size theorem] gives $E_N (alpha)>0$ for every $N>=3$. In particular the zero at $u$ concerns the limiting energy density. We estimate the finite energies in Sections 10–11.

#sub[An all-length statement for a different finite matrix]
For the signed cut with $n$ free bits and $n+1$ sites, let $D_0=(epsilon-1)$ and $T_0=1$. Write $I$ for the identity on the preceding space. The #code("Kitaev/Cut/Cube.lean")[recursion] is
$ D_(n+1)=mat(D_n,epsilon I; epsilon I,-D_n-2T_n), quad T_(n+1)=mat(0,I;I,0). $
Its signed ground eigenvalue is the eigenvalue of $D_n$ on a nonnegative unit ground vector of $D_n^2$. By the #code("Kitaev/Cut/Criterion.lean")[sign criterion], $e(u)=0$ and $epsilon>0$ imply that this eigenvalue is negative and $det D_n != 0$ at every $n$. This includes $n=502$ and every larger cut.

For each $n$, let $z_n$ denote the largest positive root of the polynomial $det D_n$ in $epsilon$. The #code("Kitaev/Cut/Extremes.lean")[extreme-root theorem] and the strict perturbation bound give $0.12943<lim_n z_n<z_n$ for every $n$. Controlling the largest roots leaves the smallest positive roots as a separate question. Equality of their two limits would prove that the zero set is an interval. This is the #code("Kitaev/Cut/Transitions.lean")[remaining transition question]. The cut-size parameter $n$ does not enter the convergence estimates of Sections 3–7.
#note[In `Theory.KitaevCut.Inset.WindowCertified` see #code(direct)[`open_bracket`], #code(bracket)[`ring_bracket`], #code(one)[`all_lengths`, `from_503_sites` and `root_bounds`], and #code("extensions/neighborhood/InsetOpen43.lean")[`root_strict`].]
#pagebreak()

= 10   Using both ends of the open chain

We return to the Pauli matrices of Section 1 before conjugation. For $0<=h=alpha<=1/2$ put $ell=1-h$, $E=E_N (h)$ and
$ U_j=P_j X_j, quad V_j=P_j X_(j+1), quad Q=ell sum_(j=0)^(N-1) U_j + h sum_(j=0)^(N-2) V_j. $
Thus $Q$ now denotes the open charge in physical units. The closing term is $h R=h X_0 Z_(N-1)$. Put $H=Q^2$, $a=U_0$, $b=U_(N-1)$ and
$ B_j=X_j X_(j+1), quad T_j=Z_j B_(j+1), quad X=B_0, quad Y=Z_(N-2). $

#sub[An inequality from two signs]
The last Majorana $c_(N-1)$ anticommutes with $Q$ and commutes with $R$. Thus $(Q plus.minus h R)^2 ≽ 2E I$ for both signs. The Hermitian matrix $S=R a+R b$ has $S^2=2 I$. Take the congruences by $I minus.plus t S$ in the respective inequalities and average. For real $t$ and $N>=4$ the #code("extensions/interference/CrossJoint.lean")[result] is
$ 0 ≼  & (1+2t^2) [H+(h^2-2E)I] \
 & - 4 h t^2 [ell (B_(N-2)+Z_0)+h (T_(N-3)+T_0)] \
 & + t^2 C-4 h t [2 ell I+h(X+Y)] , $
where $C=-b H a-a H b$. This term couples the two ends. It arises from multiplying the two different summands of $S$.

#sub[Which terms can be removed?]
Write $D tilde 0$ if, after padding by one site at each end, $D$ is a sum of half an anticommutator of the enlarged open charge with an admissible local odd matrix and a difference of translates. These identities are linear. If $e(h)=0$ and $D+v I ≽ 0$, then $v>=0$. Indeed, $v<0$ would give a #code("extensions/surface/SurfaceWitness.lean")[strict local witness] for positive density. The translated differences telescope when copies are summed along a long chain.
#key[
  #lead[Three cancellations.] Testing the charge against a corrected inner open charge and two local terms gives
  $ H-h^2 I &tilde 0, quad ell I+h(X+Y) tilde 0, \
  h I+ell(Z_0+B_(N-2)) &+h(T_0+T_(N-3)) tilde 0. $
]
#note[The #code("extensions/surface/SurfaceCertificate.lean")[first identity] uses the inner charge with its first cubic term removed. The #code("extensions/closure/ClosureShift.lean")[other two] use the padded matrices $U_0,V_0$.]
#pagebreak()

= 11   Bounding the mixed term

Set $W=(I+X)b+(I+Y)a$. With braces for the anticommutator, expansion by the Pauli relations gives
$ 2h {Q,W}= C+4h ell(2I+X+Y)+4h^2 (X+Y+2X Y). $
Add one site at each end. Let $Q_+$ be the enlarged open charge and $W_+=Z_(-1) W$, using identity factors on the extra sites as needed. The #code("extensions/interference/CrossControl.lean")[boundary identity] is
$ &2h {Q_+,W_+} - C - 4h(1-3h)(2I+X+Y) \
 &quad = 4h^2 [2(I+X)(I+Y)+(I+Z_(-1))(I+Y) \
 &quad quad quad + (I+X)(I+X_(N-1)X_N)] . $
Every product on the right is positive semidefinite since each factor is twice an orthogonal projection and the two factors commute. Here $N>=4$ ensures that $X$ and $Y$ have disjoint supports.

#sub[The scalar inequality]
Add $t^2$ times this nonnegative expression to the inequality in Section 10. This removes $C$. The padded anticommutator cancels, and the three identities in Section 10 leave, at every zero of $e$,
$ (1+2t^2)(E-h^2)<= 2 A t^2-2 h ell t, quad A=h^2+(1-3h)^2 . $
Take $t=h ell/(A+sqrt(A^2+2h^2 ell^2))$ to obtain
#key[
  $ E_N (h) <= J(h)= h^2+1/2 (A-sqrt(A^2+2h^2 ell^2)). $
  Thus a single ring above $J(h)$ proves $e(h)>0$. Conversely, a uniform upper bound on the total energy along any unbounded sequence of sizes implies $e(h)=0$.
]

#sub[An exact choice for the first zero]
For a rational comparison use $t=0.27326745$. The resulting upper bound $h^2+(2 A t^2-2h ell t)/(1+2t^2)$ is convex in $h$. At $0$ and $u$ it is strictly below $0.152468363$, hence also at $p$. Division by 503 gives the last claim of Theorem 1. The total-energy estimate also holds at every zero in $[0,u]$.
#note[See the #code("extensions/interference/CrossBound.lean")[optimized theorem], #code("extensions/interference/CrossSizes.lean")[rational comparisons] and #code("extensions/interference/CrossWindow.lean")[application]. At three sites the #code("extensions/closure/ClosureBound.lean")[separate trials] still apply.]
#pagebreak()

= 12   From the bulk to one finite ring

A small shift of the coupling on the open chain yields a two-sided estimate that also covers positive density.
#key[
  #lead[Theorem 2.] For $N>=3$ and $0<=h<=1/2$ put $ell=1-h$ and $v=sqrt(2 min(e(h),frac(E_N (h),N)))$. Then
  $ abs(E_N (h)-N e(h)) &<= h^2+ell v-v^2 \
      &<= cases(h^2+ell^2/4 & "if" h<=1/3, h ell & "if" h>=1/3) <= 1/4. $
]
Let $C_N (h)$ be the least eigenvalue of $Q^2/2$ for the open charge of Section 10. From the two signs there, $E_N<=C_N+h^2/2$. Put
$ M=N-2, quad r=1+ell/M, quad h'=h/r. $

#sub[Matching terms by shifting the coupling]
An extra site at the left adds to the open square, after padding the original square by the identity, the increment
$ D(h)=(ell^2+h^2)I+2h ell(Z_0+B_0)+2h^2 T_0. $
In the entire open square, $Z$ and $B$ each occur $N-1$ times, and $T$ occurs $N-2$ times. Move all these terms to the left by translation. Since $r h'=h$ and $M r(1-h')=(M+1) ell$, the square differs from
$ M r^2 D(h') + (h^2-ell^2/M) I $
by a sum of translated differences. To exploit this identity, start with $2 C_N (h) I <= Q^2$ and sum translates in a longer open chain. The differences telescope to bounded end terms. The sum of the translated increments at $h'$ is bounded above by the longer open square at $h'$, since the omitted square is positive. Evaluate on a ground state at $h'$, divide by the number of translates and pass to the limit. This gives
$ 2 C_N (h) <= 2 M r^2 e(h') + h^2 - ell^2/M. $

#sub[Returning to the original parameter]
By #code("Kitaev/Modulus.lean")[charge comparison], $r sqrt(2e(h')) <= sqrt(2e(h))+ell/M$. Squaring cancels the term $ell^2/M$. Therefore
$ E_N (h)-N e(h)<=h^2 +ell sqrt(2e(h))-2e(h). $
#note[See the #code("extensions/tilt/TiltMatch.lean")[shifted estimate] and #code("extensions/tilt/TiltEnergy.lean")[forward inequality].]
#pagebreak()

= 13   From one finite ring to the bulk

Write $Q_"per"=ell F+h sum_i W_i$ for the full periodic charge. Here $F=sum_i b_i$ is the sum of linear Majoranas, and $W_i=upright(i)b_i b_(i+1)c_i$ is a Hermitian involution. We have $F^2=N I$. By #code("extensions/tilt/TiltLinks.lean")[fermionic translation] every square $(Q_"per"-h W_i)^2$ is bounded below by $2 C_N I$. The #code("extensions/tilt/TiltAverage.lean")[exact sum] is
$ sum_i (Q_"per"-h W_i)^2=(N-2)Q_"per"^2+ell {Q_"per",F}+N h^2 I . $

#sub[Eliminating the mixed term]
Multiply the inequality for this sum by $t>=0$ and add the positive square $ell(Q_"per"-t F)^2$ on the upper side. The mixed term disappears. Test on a ground vector of the periodic Hamiltonian and divide by $N$. Writing $d=E_N/N$ gives
$ 2t C_N <= 2t (N-2)d + t h^2 + ell (2d+t^2). $
The #code("Kitaev/SpinEstimate.lean")[open-chain comparison] gives $N e<= C_N + h^2/2$. Thus
$ 2t (N e-E_N-h^2+2d)<=ell(t^2+2d). $
Take $t=sqrt(2d)$ for $d>0$. When $d=0$ divide first by $2t$ for positive $t$ and let $t$ approach zero. In both cases
$ N e-E_N <= h^2+ell sqrt(2d)-2d . $

#sub[The quarter bound]
In the direction in which the difference is nonnegative, the right side of the corresponding estimate uses the smaller of the two energy densities. This gives the first inequality of Theorem 2. Comparing with the solvable endpoint gives $0<=v<=1-2h$. The quadratic $h^2+ell v-v^2$ takes its maximum at $v=ell/2$ if $h<=1/3$, and at $1-2h$ otherwise. The first maximum is a convex function of $h$ on $[0,1/3]$ with both endpoint values at most $1/4$. The second is $h(1-h)<=1/4$.
#key[
  #lead[Finite test.] For example, $E_N (h)>15/16$ at a single size implies $N e(h)>11/16$. Also $E_N (h)<=1/4$ on any unbounded sequence of sizes forces $e(h)=0$.
]
#note[The #code("extensions/tilt/TiltError.lean")[two-sided theorem] is #raw("Theory.KitaevBlock.Tilt.quarter"). Its size index is $N-3$.]
#pagebreak()

= 14   Verification and references

Use the #link(home + "/tree/1f185c4b513954ff947feb91cd63981cf2614669")[source snapshot] with Lean 4.38.0-rc2 and the pinned Mathlib. The #code("extensions/certified/README.md")[proof guide] gives full commands and hardware requirements. From the project root with Python 3.11 or newer, the short checks are
#block(width:100%,inset:9pt,fill:rgb("#f0f4f6"))[
  #raw("sha256sum --check --quiet verification/sources.sha256")#linebreak()
  #raw("python3 -B extensions/certified/quick.py")#linebreak()
  #raw("python3 -B extensions/certified/check.py --sources-only")
]
They check file integrity, exact scalar inequalities given the matrix estimates and the expansion of 3,303 Lean modules. For the full upper bound, build the library, install NumPy and python-flint, and use an empty work directory with at least 60 GiB free.
#block(width:100%,inset:9pt,fill:rgb("#f0f4f6"))[
  #raw("work=$(mktemp -d)")#linebreak()
  #raw("nice -n 10 lake env python3 -B extensions/certified/check.py --work \"$work\"")
]
The verifier regenerates 872 inputs, checks their hashes, builds the modules and runs kernel replay. The #code("extensions/certified/records/full.log")[replay] checks 87,906 declaration types. It excludes 38 generated recursion helpers and one generated constructor index implementation. The bracket adds two checked declarations. The 23 #code("extensions/certified/records/axioms.txt")[axiom reports] use only propositional extensionality, classical choice and the quotient axiom.

#sub[Further checks]
Follow the guide for the lower bound and the bracket. Keep the work directory for the #code("extensions/neighborhood/README.md")[neighborhood] and #code("extensions/interference/README.md")[joint trial] checks with the certified base. The #code("extensions/tilt/README.md")[quarter bound] needs only the base library. These proofs use separate kernel replays.

#sub[References]
#small[
  [1] U. Miura, K. Shimomura and K. Totsuka. Interacting Kitaev chain with $cal(N)=1$ supersymmetry. #link("https://doi.org/10.1103/PhysRevB.109.085141")[Physical Review B 109, 085141 (2024)].#parbreak()
  [2] U. Miura and K. Totsuka. Emergent spacetime supersymmetry in an interacting Kitaev chain with explicit supersymmetry. #link("https://doi.org/10.1103/PhysRevB.111.075136")[Physical Review B 111, 075136 (2025)].#parbreak()
  [3] B. Kuprel. #code("output/pdf/kitaev-bound.pdf")[Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain]. Preprint, December 2026.#parbreak()
  [4] B. Kuprel. #code("output/pdf/B28-lean.pdf")[Lean-verified bounds for supersymmetry restoration in the interacting Kitaev chain]. Research note, version 1.7.0, December 2026.#parbreak()
  [5] B. Kuprel. #code("output/pdf/B28-below.pdf")[The first zero lies below 0.47 in the supersymmetric Kitaev chain]. Research note, version 1.8.0, December 2026.
]
#note[Authorship and AI use. Brett Kuprel directed the project. OpenAI Codex (GPT-6) assisted with the proofs, computations, verification, Lean formalization and writing. The original preprint records earlier contributions by Codex and Anthropic Claude. This note has not been peer reviewed.]
