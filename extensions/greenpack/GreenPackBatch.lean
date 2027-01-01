import GreenPackTest

/-!
# Splitting the kernel computation into intervals of degrees
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

structure Block where
  cls : ℕ
  rep : ℕ
  den : ℕ
  coeff : ℕ → ℕ

def idx (k : ℕ) (b : Block) (w : ℕ) : Fin (k+1) := Fin.ofNat (k+1) (part b.cls w)

def src (b : Block) (a : Fin k) := part b.rep a.val

def input (k : ℕ) (b : Block) : Data k := fun i a => b.coeff (i*k + a.val)

def basic (n k r s : ℕ) (b : Block) : Bool :=
  routes (idx k b) (src b) n 16 && header n (k+1) (2*(k+1)) r s b.den

def work (n k r s : ℕ) (b : Block) (i : ℕ) : Bool :=
  allFin (rowOK n (2*(k+1)) r s b.den (idx k b) (src b) (input (k+1) b) i)

def batch (f : ℕ → Bool) (lo hi : ℕ) : Bool := each (fun i => f (lo+i)) (hi-lo)

variable {f : ℕ → Bool} {lo hi mid : ℕ}

theorem batch_true (h : batch f lo hi = true) (h1 : lo ≤ i) (h2 : i < hi) : f i = true := by
  have e := each_true h (i-lo) (by omega)
  simpa only [Nat.add_sub_of_le h1] using e

theorem join (ha : batch f lo mid = true) (hb : batch f mid hi = true) :
    batch f lo hi = true := by
  refine each_ok fun i h => ?_
  rcases lt_or_ge (lo+i) mid with q|q
  · exact batch_true ha (by omega) q
  · exact batch_true hb q (by omega)

theorem success {b : Block} (hb : basic n k r s b = true)
    (hc : batch (work n k r s b) 0 (2*(k+1)+1) = true) :
    GreenRows.Valid n := by
  rw [basic,Bool.and_eq_true] at hb
  apply valid_of_rows (U := input _ b) hb.2 hb.1
  intro i hi a
  have e := batch_true hc (Nat.zero_le i) (by omega)
  rw [work] at e
  exact allFin_true e a

end
end Theory.KitaevPauli.Ring.GreenPack
