import InsetRelaySolve

/-!
# Lyapunov certificates

P is a storage matrix and Q the matrix remaining after one step,
with the squared rate written as an exact rational. The matrices
D and E certify the positive margins.
-/
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal
open Board
open Guard (Rows)

structure Hold where
  P : Rows
  Q : Rows
  D : Rows
  E : Rows
  X : Bool → Rows

namespace Hold
variable (g : Hold) (A : Bool → Rows) (n : ℕ)
def top : ℕ := (2^26+1)^2
def bot : ℕ := 2^52

def store := slab n g.P
def tailCost := slab n g.Q
def first := slab n g.D
def last := slab n g.E
def cmd (d : Bool) := slab n (A d)
def step (d : Bool) := slab n (g.X d)
def drop := ((g.store n).sub (diag scale)).sub (g.tailCost n)
def direct (d : Bool) := loss n n n (A d) (g.X d)
def total := ((g.direct A n false).add (g.direct A n true)).scale top

def input (i : ℕ) :=
  clipped n (2^238) g.P i && checkRaw n radius g.Q i &&
  checkRaw n radius g.D i && checkRaw n radius g.E i &&
  checkRaw n radius (g.X false) i && checkRaw n radius (g.X true) i &&
  symmetricRow n (g.store n) i
def walk (d : Bool) := agree n (act n n g.P (A d)) (g.step n d)
def combine := snap n (2^300) (scale*bot) (g.total A n) (g.drop n)
def initial := squareRow n (g.store n) (g.first n)
def final := squareRow n (g.tailCost n) (g.last n)

structure Checked : Prop where
  input : ∀ i < n, g.input n i = true
  zero : ∀ i < n, g.walk A n false i = true
  one : ∀ i < n, g.walk A n true i = true
  combined : ∀ i < n, g.combine A n i = true
  initial : ∀ i < n, g.initial n i = true
  final : ∀ i < n, g.final n i = true

end Hold
end Theory.KitaevCut.Inset.Machine.Iron.Metal
