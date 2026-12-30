import InsetGlowImages

/-!
# Certificate for the central quadratic form

Store each rectangular image only once. The two long inner products
can be checked in separate groups of output rows.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Board Metal
open Guard (Rows)

def liftRows (k m n : ℕ) (A X Y : Rows) (i : ℕ) :=
  clipped n (2^238) Y i && agree n (advance k m n A X) (slab n Y) i

def spinRows (k m n : ℕ) (A X Y : Rows) (i : ℕ) :=
  clipped n (2^238) Y i && agree n (spin k m n A X) (slab n Y) i

structure Mist where
  H : Rows
  J : Rows
  G : Rows
  E : Rows
  K : Rows
  D : Rows

namespace Mist
variable (c : Mist) (l m n : ℕ) (R : Relay) (U V X : Rows)

def joined := copyRow n (2^234) ((slab n c.J).add (slab n c.H)) c.G
structure Checked : Prop where
  hit : ∀ i < l*m, spinRows m m n U (R.diff n) c.H i = true
  add : ∀ i < l*m, spinRows m m n U R.F c.J i = true
  coupled : ∀ i < l*m, c.joined n i = true
  select : ∀ i < l*m, liftRows l m n V X c.E i = true
  row : ∀ i < l*m, spinRows m m n U c.E c.K i = true
  pair : ∀ i < n, roundTrans (l*m) n n c.K X c.D i = true
end Mist

structure Wing where
  A : Rows
  X : Rows
  D : Rows

namespace Wing
variable (w : Wing) (l k m n : ℕ) (G H Z : Rows)

def trans := copyRow l (2^236) ((slab k G).turn l) w.A
structure Checked : Prop where
  transpose : ∀ i < k, w.trans l k G i = true
  out : ∀ i < k*m, liftRows l m n w.A H w.X i = true
  pair : ∀ i < n, roundTrans (k*m) n n w.X Z w.D i = true
end Wing
end Theory.KitaevCut.Inset.Machine.Iron
