import InsetRotorSource

/-!
# Checks on the auxiliary rational realizations
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Guard (Rows)
open Metal Board KitaevCheck Coef

structure Motion where
  T : Rows
  b : Rows

namespace Rotor

variable (a : Rotor) (f : Motion) (c : Relay) (n k : ℕ)

def look (i : ℕ) :=
  decide (a.s.trans false (single a.left) i = 0) &&
  decide (a.s.trans true (single a.left) i =
    if i = vacuum a.left then (a.s.unit:ℤ) else 0) &&
  decide (a.s.trans false (strip a.left) i * a.num =
    if i = strip a.left then ((a.s.unit*a.den:ℕ):ℤ) else 0) &&
  decide (a.s.trans true (strip a.left) i = 0) &&
  decide (a.s.trans false (final a.left) i = 0) &&
  decide (a.s.trans true (final a.left) i =
    if i = strip a.left then (a.s.unit:ℤ) else 0)

def sight :=
  decide (a.s.vacuum = vacuum a.left) &&
  decide (a.s.seed (single a.left) = 0) &&
  decide (a.s.seed (strip a.left) = 1) &&
  decide (a.s.seed (final a.left) = 0) &&
  every a.look (choices a.left)

def onStep (d : Bool) (i : ℕ) :=
  checkRaw k radius (c.B d) i && every (fun j =>
    (a.auxStep d i j).near ((slab k (c.B d)).cell i j) &&
    (a.auxStep d i j).grade (a.grade i) (d ^^ a.grade j)) k

def onSeed (i : ℕ) :=
  clipped 1 (2^225) f.b i &&
  (a.start i).near ((slab 1 f.b).cell i 0) &&
  (a.start i).grade (a.grade i) false

def onRead (i : ℕ) :=
  clipped k (2^226) f.T i && every (fun j =>
    ((a.read i j).near ((slab k f.T).cell i j) &&
    (a.read i j).grade (a.s.odd i) (!a.grade j)) &&
    ((int (a.s.seed i)).times (a.start j)).near ((slab 1 c.F).cell (i*k+j) 0)) k

structure Checked : Prop where
  signs : a.sight = true
  equation : ∀ i < 83, a.balance i = true
  zero : ∀ i < k, a.onStep c k false i = true
  one : ∀ i < k, a.onStep c k true i = true
  start : ∀ i < k, a.onSeed f i = true
  weights : ∀ i < n, a.onRead f c k i = true

end Rotor
end Theory.KitaevCut.Inset.Machine.Iron
