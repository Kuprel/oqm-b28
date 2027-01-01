import MarkRunBarrier

/-!
# A local comparison between successive normalized counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.MarkRun
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d δ ε ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real

def ratio (n k j : ℕ) : ℝ := (count n k j:ℝ)/(Nat.choose (2*k) j:ℝ)

def jump (n k j : ℕ) : Prop :=
  (2*k-j)*count n k j < (j+1)*count n k (j+1)

theorem share_iff (n : ℕ) (hj : j < k) (r : ℝ) :
    share k j ≤ r*copiesMean n k j ↔
    ((j:ℝ)+1)*count n k (j+1) ≤ r*((2*k-j:ℕ):ℝ)*count n k j := by
  have hc := positive n (show j+1 ≤ k by omega)
  have hf : (0:ℝ) < (k:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  rw [share_formula hj,copiesMean,Nat.cast_sub hj.le,
    Nat.cast_sub (show j ≤ 2*k by omega),Nat.cast_mul,Nat.cast_ofNat,
    ← mul_div_assoc,div_le_div_iff₀ (denom hj) hc]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hf]
  ring_nf

theorem jump_iff (n : ℕ) (hj : j < k) :
    jump n k j ↔ barrier k j < extrasMean n k j := by
  have h := (share_iff n hj 1).not
  rw [one_mul,one_mul,share] at h
  rw [jump,extrasMean,lt_sub_comm,← not_le,← not_le (a := (j:ℝ)+1-barrier k j)]
  rw [h]
  norm_cast

theorem ratio_le (n : ℕ) (hj : j < k) (r : ℝ) (h : share k j ≤ r * copiesMean n k j) :
    ratio n k (j+1) ≤ r * ratio n k j := by
  have hc := (share_iff n hj r).mp h
  have hp : (0:ℝ) < (Nat.choose (2*k) (j+1):ℝ) := by
    exact_mod_cast Nat.choose_pos (show j+1 ≤ 2*k by omega)
  have hq : (0:ℝ) < (Nat.choose (2*k) j:ℝ) := by
    exact_mod_cast Nat.choose_pos (show j ≤ 2*k by omega)
  have hh : (Nat.choose (2*k) (j+1):ℝ)*(j+1) =
      (Nat.choose (2*k) j:ℝ) * ((2*k-j:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (2*k) j
  rw [ratio,ratio,← mul_div_assoc,div_le_div_iff₀ hp hq]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+1 by positivity)
  rw [mul_assoc _ (Nat.choose (2*k) (j+1):ℝ),hh]
  linarith only [mul_le_mul_of_nonneg_left hc hq.le]

end
end Theory.KitaevPauli.Ring.MarkRun
