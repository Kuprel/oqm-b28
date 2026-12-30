import InsetArrayMatch

/-!
# Testing the stationarity equations

The first row index in an array is a high state. The second index
is either the vacuum or one of two transitions at the other end.
The arbitrary multipliers are supplied exactly at the dyadic scale.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal
open Board
open Guard (Rows)

def colsT (k d : ℕ) (A : Board) : Board where
  cell i j := A.cell j (d+i)
  row i := pack k (fun j => A.cell j (d+i))
  cap := A.cap

def front (h m n d : ℕ) (A B : Rows) :=
  fast h n (fun i t => pick (A t) (d+i/m)) (fun i t => B (t*m+i%m))
    (left h m (colsT h d (slab (width h) A)) (slab n B))

def across (m n : ℕ) (A B : Rows) :=
  fast m n (fun i t => pick (A t) (i%width m)) (fun i t => B (i/width m*m+t))
    (right m (width m) (colsT m 0 (slab (width m) A)) (slab n B))

def extend (l : ℕ) (A : Board) : Board where
  cell i j := if i < l then A.cell i j else 0
  row i := if i < l then A.row i else 0
  cap := A.cap

def branch (m i : ℕ) (A B : Board) : Board :=
  if i%width m = 0 then Board.zero else if i%width m ≤ m then A else B

def part (m i : ℕ) := i/width m*m + (i%width m - 1)%m

def fork (m : ℕ) (A B : Board) : Board where
  cell i := (branch m i A B).cell (part m i)
  row i := (branch m i A B).row (part m i)
  cap := A.cap+B.cap

structure Lamp where
  lam : Rows
  mu : Rows
  p : Rows
  z : Rows
  c : Rows
  high : ℕ
  low : ℕ

namespace Lamp
variable (w : Lamp) (b : Block) (u v : Storage) (pay : Rows) (h a m n : ℕ)

def ports := fork m (front h m n 1 u.P w.lam) (front h m n (1+h) u.P w.lam)
def rest := (slab n b.H).add (extend (2*a*width m) (slab n w.z))
def full := ((w.rest b a m n).scale scale).add (w.ports u h m n)
def residual := (w.full b u h a m n).sub (across m n v.P w.p)
def live (i : ℕ) := (w.high >>> (i/width m)) % 2 == (w.low >>> (i%width m)) % 2

def inputs (i : ℕ) := checkRaw n radius w.lam i && checkRaw n radius w.p i
def data (i : ℕ) := checkRaw n radius w.mu i && checkRaw n radius w.c i
def rail := checkRaw n radius w.z
def value (i : ℕ) :=
  checkRaw n radius pay i && agree n (loss (a*width m) n n w.mu w.c) (slab n pay) i
def joint (i : ℕ) :=
  if w.live m i then (w.residual b u v h a m n).check n (2^344) i else true

structure Checked : Prop where
  inputs : ∀ i < h*m, w.inputs n i = true
  data : ∀ i < a*width m, w.data n i = true
  rail : ∀ i < 2*a*width m, w.rail n i = true
  value : ∀ i < n, w.value pay a m n i = true
  joint : ∀ i < h*width m, w.joint b u v h a m n i = true

end Lamp
end Theory.KitaevCut.Inset.Machine.Iron.Metal
