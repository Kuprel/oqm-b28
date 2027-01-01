import GreenTableCertify

/-!
# Compact input format for kernel reduction
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenTable
open Survival UnsolvedTargets GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

/-- Labels, representatives and shifted signed matrix entries occupy
16-bit fields. The numerator is a tree of natural number literals. -/
structure Bundle where
  labels : ℕ
  reps : ℕ
  Z : ℕ
  V : ℕ
  den : ℕ
  polys : ℕ → ℕ

def leaf (x : ℕ) : ℕ → ℕ := fun _ => x
def node (f g : ℕ → ℕ) : ℕ → ℕ :=
  fun i => if i % 2 = 0 then f (i/2) else g (i/2)

def part (u i : ℕ) := (u >>> (16*i)) &&& 65535

def word (x : Bits n) : ℕ :=
  isum (fun i => if h : i < n then
    if x ⟨i,h⟩ = 0 then ↑((1:ℕ) <<< i) else 0 else 0) n |>.toNat

def label (n k : ℕ) (b : Bundle) (x : Bits (n+3)) : Fin (k+1) :=
  Fin.ofNat (k+1) (part b.labels (word x))

def rep (n k : ℕ) (b : Bundle) (i : Fin (k+1)) : Bits (n+3) :=
  fun j => if (part b.reps i.val).testBit j.val then 0 else 1

def square (k x : ℕ) : Sq k := fun i j => (part x (k*i.val+j.val):ℤ) - 32768

def polys (k : ℕ) (b : Bundle) : NatSq k := fun i j => b.polys (k*i.val+j.val)

def check (n k s : ℕ) (b : Bundle) : Bool :=
  checked (2*(k+1)) s (s-16) b.den (square (k+1) b.Z) (square (k+1) b.V)
    (polys (k+1) b) (label n k b) (rep n k b)

theorem check_sound {b : Bundle} (h : check n k s b = true) : GreenRows.Valid n := sound h

end
end Theory.KitaevPauli.Ring.GreenTable
