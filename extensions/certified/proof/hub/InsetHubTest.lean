import InsetRimSupports

/-!
# Short products inside the two long systems

All large matrices can be assembled from these small blocks. The
denominator is 2^224 throughout. Products are compared before
rounding, including products with the full common Gram matrix.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Board KitaevCheck
open Guard (Rows)

def roundProduct (k n : ℕ) (A B C : Rows) (i : ℕ) :=
  clipped n (2^237) C i && agree n (act k n A B) (slab n C) i

def roundTrans (m k n : ℕ) (A B C : Rows) (i : ℕ) :=
  clipped n (2^237) C i && agree n (loss m k n A B) (slab n C) i

structure Hub where
  G : Rows
  Tt : Rows
  Z : Rows
  E : Rows
  U : Rows
  V : Rows
  TV : Rows
  Ub : Rows
  Vb : Rows
  UA : Bool → Rows
  VA : Bool → Rows
  AA : Bool → Rows
  Two : Rows

namespace Hub
variable (b : Hub) (a : Rotor) (z : Shell.Rect) (f : Low) (v : Motion)
    (c : Relay) (n k : ℕ)

def common (i : ℕ) := clipped k (2^236) b.G i && every (fun j =>
  decide ((slab k b.G).cell i j = (slab 1 c.X).cell (i*k+j) 0)) k

def mirror (j : ℕ) := clipped n (2^226) b.Tt j && every (fun i =>
  decide ((slab n b.Tt).cell j i = (slab k v.T).cell i j)) n

def original (i : ℕ) :=
  clipped n (2^230) b.Z i && clipped n (2^225) b.E i && every (fun j =>
    decide ((slab n b.Z).cell i j = z i j * (2:ℤ)^144) &&
    decide ((slab n b.E).cell i j = if i = a.s.vacuum ∧ j = a.s.vacuum then (scale:ℤ)
      else 0)) n

structure Checked : Prop where
  common : ∀ i < n, b.common c k i = true
  mirror : ∀ i < k, b.mirror v n k i = true
  original : ∀ i < n, b.original a z n i = true
  U : ∀ i < n, roundProduct k n b.G b.Tt b.U i = true
  V : ∀ i < k, roundTrans n k n b.G f.Y b.V i = true
  TV : ∀ i < n, roundProduct k n v.T b.V b.TV i = true
  Ub : ∀ i < n, roundProduct n 1 b.U f.b b.Ub i = true
  Vb : ∀ i < k, roundProduct n 1 b.V f.b b.Vb i = true
  UA (d : Bool) : ∀ i < n, roundProduct n n b.U (c.A d) (b.UA d) i = true
  VA (d : Bool) : ∀ i < k, roundProduct n n b.V (c.A d) (b.VA d) i = true
  AA (d : Bool) : ∀ i < n, roundProduct n n (c.A d) (c.A false) (b.AA d) i = true
  Two : ∀ i < n, roundProduct n n (c.A true) (c.A true) b.Two i = true

end Hub
end Theory.KitaevCut.Inset.Machine.Iron
