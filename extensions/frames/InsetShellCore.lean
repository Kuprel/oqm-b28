import InsetMinorCore

/-!
# Sparse integer equations for the two small boundary bases

There are two arrangements of the same mixed inverse. In the first
arrangement the fixed indices are the second row and first column.
Interchanging the arrangement leaves two sparse sums for the Gram
and a single sparse sum for the crossing block.
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Shell
open Guard KitaevCheck

abbrev Rect := ℕ → ℕ → ℤ

def total2 (f : ℕ → ℕ → ℤ) (n : ℕ) : ℤ :=
  total (fun i => total (f i) n) n

structure Side where
  unit : ℕ
  scale : ℕ
  vacuum : ℕ
  seed : ℕ → ℤ
  odd : ℕ → Bool
  trans : Bool → Rect
  gram : Rect
  weight : Rect
  diag : ℕ → ℕ
  axis : ℕ → ℕ

def pairTerm (s : Side) (z : Bool) (i j c d : ℕ) : ℤ :=
  s.trans z i c * s.trans z j d * s.gram c d

def moment (n : ℕ) (s : Side) (i j : ℕ) : ℤ :=
  total2 (fun c d => pairTerm s false i j c d + pairTerm s true i j c d) n

def stein (n : ℕ) (s : Side) (i j : ℕ) : ℤ :=
  total (fun k => (s.diag k:ℤ) * (s.trans false k i * s.trans false k j +
    s.trans true k i * s.trans true k j)) n

def storage (n : ℕ) (s : Side) (i : ℕ) : Bool :=
  decide (0 < s.axis i) && decide (0 < s.diag i) &&
  decide ((1001:ℤ)^2 * total (fun j => |stein n s i j| * s.axis j) n ≤
    1000^2 * (s.unit:ℤ)^2 * ((s.diag i:ℤ)-1) * s.axis i)

def equation (n : ℕ) (s : Side) (i j : ℕ) : Bool :=
  decide (s.gram i j = s.gram j i) &&
  decide ((s.gram i j - s.seed i * s.seed j * s.scale) * (s.unit:ℤ)^2 = moment n s i j)

def testSide (n : ℕ) (s : Side) : Bool :=
  decide (0 < s.unit) && decide (0 < s.scale) &&
    every (fun i => storage n s i && every (equation n s i) n) n

structure Entry where
  i : ℕ
  j : ℕ
  amount : ℤ

abbrev Grid := ℕ → ℕ → List Entry

def eval (u : Rect) : List Entry → ℤ
  | [] => 0
  | x :: xs => x.amount * u (x.i % 26) (x.j % 38) + eval u xs

def atPair (s : List Entry) (i j : ℕ) : ℤ :=
  eval (fun x y => if x = i ∧ y = j then 1 else 0) s

structure Data where
  left : Side
  right : Side
  unit : ℕ
  primary : Grid
  other : Grid
  column : Grid
  index : ℕ → ℕ → ℕ
  place : Bool → ℕ → ℕ × ℕ
  correction : Rows

def extent (o : Bool) := if o then 492 else 496

namespace Data
variable (D : Data)

def sign (i j : ℕ) := xor (D.left.odd i) (D.right.odd j)
def code (o : Bool) (i : ℕ) := ((D.place o i).1 % 26,(D.place o i).2 % 38)
def decodes (i j : ℕ) : Bool :=
  decide (D.index i j < extent (D.sign i j)) &&
  decide (D.code (D.sign i j) (D.index i j) = (i,j))

def encodes (o : Bool) (z : ℕ) : Bool :=
  let p := D.code o z
  decide (D.index p.1 p.2 = z) && decide (D.sign p.1 p.2 = o)

def testCodes : Bool :=
  every (fun i => every (D.decodes i) 38) 26 &&
  every (D.encodes false) 496 && every (D.encodes true) 492

def mixed (i j k l : ℕ) := atPair (D.primary j k) i l

def step (i j k l : ℕ) :=
  D.left.trans false k i * D.right.trans false j l +
  D.left.trans true k i * D.right.trans true j l

def denominator : ℤ := (D.left.unit:ℤ) * D.right.unit

def resolves (i j k l : ℕ) : Bool :=
  decide (D.mixed i j k l = atPair (D.other i l) k j) &&
  decide (D.step i j k l = atPair (D.column k l) i j) &&
  decide (D.mixed i j k l * D.denominator -
    eval (D.mixed i j) (D.column k l) =
    if i = k ∧ j = l then D.denominator * D.unit else 0)

def slice (i : ℕ) : Bool :=
  every (fun j => every (fun k => every (D.resolves i j k) 38) 26) 38

def H (i j k l : ℕ) : ℤ :=
  eval (fun c d => D.left.gram i c * D.right.gram l d) (D.primary j k)

def G (p q : ℕ × ℕ) : ℤ :=
  D.H p.1 p.2 q.1 q.2 + D.H q.1 q.2 p.1 p.2 -
    D.left.gram p.1 q.1 * D.right.gram p.2 q.2 * D.unit

def O (p q : ℕ × ℕ) : ℤ :=
  eval (fun c d => D.left.weight q.1 c * D.right.weight p.2 d) (D.other p.1 q.2) -
    D.left.weight q.1 p.1 * D.right.weight p.2 q.2 * D.unit

def gUnit : ℤ := (D.left.scale:ℤ)*D.right.scale*D.unit
def checkGram (o : Bool) (a : ℤ) (i j : ℕ) : Bool :=
  let x := D.G (D.code o i) (D.code o j)
  decide (|(a*D.gUnit - x*2^98)*10^6 -
    (if i = j then D.gUnit*2^98 else 0)| ≤ D.gUnit*10^6*2^58)

def checkBlock (a : ℤ) (i j : ℕ) : Bool :=
  let x := D.O (D.code true i) (D.code false j)
  decide (|(elem (D.correction i) j * 2^50 - a*2^40)*D.unit - x| ≤ (D.unit:ℤ)*2^45)

def roundRow (v : Minor.ListData) (i : ℕ) : Bool :=
  every (fun j => D.checkGram false (Minor.rev 496 (v.e i) j) i j) 496 &&
    (if i < 492 then
      every (fun j => D.checkGram true (elem (v.f i) j) i j) 492 &&
      every (fun j => D.checkBlock (elem (v.k i) j) i j) 496
    else true)

structure Valid (v : Minor.ListData) : Prop where
  left : testSide 26 D.left = true
  right : testSide 38 D.right = true
  pos : 0 < D.unit
  codes : D.testCodes = true
  mixed : ∀ i < 26, D.slice i = true
  approx : ∀ i < 496, D.roundRow v i = true

end Data
end Theory.KitaevCut.Inset.Machine.Shell
