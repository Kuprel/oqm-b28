import InsetSlotForm

/-!
# A reconstruction plan for the visible triple

Coordinates are indexed in the order root, zero child, one child.
The first equation is the vacancy equation. It is followed by one
equation for each root coordinate at each of the two ends. All sparse
indices are interpreted modulo the corresponding finite length.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Slot
open Shell
open Guard (Rows)

def pos (k i j : ℕ) := (k*26+i)*38+j
def oddAt (a b : Side) (i j : ℕ) := xor (a.odd i) (b.odd j)

def tick (a b : Side) (k i j : ℕ) : Form :=
  if oddAt a b i j == (k == 2) then Form.atPos (pos k i j) else Form.nil

def coord (a b : Side) (r : ℕ) := tick a b (r/988%3) (r/38%26) (r%38)

def edge (a : Side) (n i : ℕ) (X : ℕ → ℕ → Form) : Form :=
  let root := (X 0 i).sub (Form.mul (a.seed i) (X 0 a.vacuum))
  let child (d : Bool) (k : ℕ) :=
    Form.total (fun j => Form.mul (a.trans d i j) (X k j)) n
  (Form.mul a.unit root).sub ((child false 1).add (child true 2))

def equation (a b : Side) (r : ℕ) : Form :=
  if r = 0 then tick a b 0 a.vacuum b.vacuum
  else
    let i := (r-1)/38%26
    let j := (r-1)%38
    if r ≤ 988 then edge a 26 i (fun d k => tick a b d k j)
    else edge b 38 j (fun d k => tick a b d i k)

def arity (z : ℕ) := z%65536
def pointer (z k : ℕ) := (z >>> (16+400*k))%65536
def amount (z k : ℕ) : ℤ := (((z >>> (32+400*k))%2^384 : ℕ) : ℤ) - 2^383
def combine (z : ℕ) (f : ℕ → Form) :=
  Form.total (fun k => Form.mul (amount z k) (f (pointer z k))) (arity z)

structure Plan where
  free : Rows
  den : Rows
  times : Rows
  radius : Rows
  terms : Rows
  proof : Rows
  image : Rows

namespace Plan
variable (p : Plan) (a b : Side)

def exact (r : ℕ) := combine (p.terms r) (fun k => Form.atPos (k%525))
def point (k : ℕ) := coord a b (p.free (k%525))
def propose (r : ℕ) := Form.mul ((p.den r:ℤ)*p.times r) (coord a b r)
def explain (r : ℕ) :=
  (Form.mul (p.times r) (combine (p.terms r) (p.point a b))).add
    (combine (p.proof r) (equation a b))

def same (r : ℕ) :=
  decide (0 < p.times r) &&
  decide ((p.propose a b r).cap + (p.explain a b r).cap < radix) &&
  decide ((p.propose a b r).code = (p.explain a b r).code)

def short (r : ℕ) : Form :=
  ⟨(slab 525 p.image).row r,2^240,(slab 525 p.image).cell r⟩

def diff (r : ℕ) := (Form.mul scale (p.exact r)).sub (Form.mul (p.den r) (p.short r))

def round (r : ℕ) :=
  decide (0 < p.radius r) && decide (p.radius r ≤ 2 * p.den r) &&
  decide (4 * p.radius r ≤ radix) && decide (4 * (p.diff r).cap ≤ radix) &&
  Board.checkRaw 525 Iron.radius p.image r &&
  (slab 525 p.image).check 525 (2^240) r && tight 525 (p.radius r) (p.diff r).code

structure Checked : Prop where
  left : a.vacuum < 26
  right : b.vacuum < 38
  same : ∀ r < 2964, p.same a b r = true
  round : ∀ r < 2964, p.round r = true

end Plan
end Theory.KitaevCut.Inset.Machine.Iron.Slot
