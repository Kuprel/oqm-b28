import GreenPackBase

/-!
# Direct application of a row using only the sites and their two-bit flips
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable (L : ℕ → Fin k) {w : ℕ}

def classOf (L : ℕ → Fin k) (x : Bits (n+3)) := L (encode x)

def zRun (n : ℕ) (w : ℕ) (u : Fin k → ℤ) : ℤ :=
  sumFin fun j : Fin (n+3) => if w.testBit j.val then
    ↑(n+3 : ℕ) * (u (L w) - u (L (neighbor w j))) else 0

def vRun (n : ℕ) (w : ℕ) (u : Fin k → ℤ) : ℤ :=
  sumFin fun j : Fin (n+3) => (if w.testBit j.val then 2 * u (L w) else 0) -
    u (L (neighbor w j))

theorem single_sum (x : Bits (n+3)) (u : Fin k → ℤ) :
    ∑ i, single (classOf L) x i * u i = u (L (encode x)) := by
  rw [Finset.sum_eq_single (L (encode x))]
  · simp [GreenTable.single,classOf]
  · intro b _ hb
    simp [GreenTable.single,classOf,Ne.symm hb]
  · simp

theorem z_run (hw : w < 2^(n+3)) (u : Fin k → ℤ) :
    zRun L n w u = ∑ i, zEntry (classOf L) (digitsOf (n+3) w) i * u i := by
  simp only [zRun,zEntry,sumFin_eq,Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : digitsOf (n+3) w j = 0 ↔ w.testBit j.val := by
    simp [digitsOf,readBit]
  by_cases h : w.testBit j.val
  · simp only [he,h,ite_true,mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib,
      single_sum,enc_digits hw,neighbor_code hw]
  · simp [he,h]

theorem v_run (hw : w < 2^(n+3)) (u : Fin k → ℤ) :
    vRun L n w u = ∑ i, vEntry (classOf L) (digitsOf (n+3) w) i * u i := by
  simp only [vRun,vEntry,sumFin_eq,Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : digitsOf (n+3) w j = 0 ↔ w.testBit j.val := by
    simp [digitsOf,readBit]
  simp only [he,sub_mul,Finset.sum_sub_distrib,single_sum,neighbor_code hw]
  by_cases h : w.testBit j.val
  · simp only [h,ite_true,mul_assoc,← Finset.mul_sum,single_sum,enc_digits hw]
  · simp [h]

theorem z_pack (hw : w < 2^(n+3)) :
    zRun L n w (units s) = packed s (zEntry (classOf L) (digitsOf (n+3) w)) := by
  rw [z_run L hw,packed]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem v_pack (hw : w < 2^(n+3)) :
    vRun L n w (units s) = packed s (vEntry (classOf L) (digitsOf (n+3) w)) := by
  rw [v_run L hw,packed]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end
end Theory.KitaevPauli.Ring.GreenPack
