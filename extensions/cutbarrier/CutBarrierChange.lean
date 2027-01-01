import CutBarrierNorm

/-!
# Changing a finite signed square inside a short interval
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.Barrier
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization
noncomputable section
variable {n : ℕ} {a b c d e s t k r : ℝ} {u v w z y : Cube n → ℝ}

variable {M : ℝ}

theorem change_eq (v : Cube n → ℝ) (i : Cube n) (c k : ℝ) :
    sqAt k v i - sqAt c v i = (k-c) *
      ((D k n *ᵥ (direction n *ᵥ v)) i + (direction n *ᵥ (D c n *ᵥ v)) i) := by
  have hm : D k n * D k n - D c n * D c n =
      (k-c) • (D k n * direction n + direction n * D c n) := by
    have h : D k n - D c n = (k-c) • direction n := by
      rw [affine k c,add_sub_cancel_left]
    rw [smul_add,← mul_smul_comm,← smul_mul_assoc,← h,mul_sub,sub_mul]
    abel
  rw [sqAt,sqAt,← Pi.sub_apply,← sub_mulVec,hm,smul_mulVec,add_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec,Pi.smul_apply,smul_eq_mul,Pi.add_apply]

theorem change_le (hM : 0 ≤ M) (hv : ∀ i, |v i| ≤ 2*M)
    (hc : |c| ≤ 1) (hk : |k| ≤ 1) (he : |k-c| ≤ d) (i : Cube n) :
    |sqAt k v i - sqAt c v i| ≤ 12*(n+1:ℝ)^2*d*M := by
  have h := cut_le (u := direction n *ᵥ v) hk (by positivity : 0 ≤ (n+1:ℝ)*(2*M))
    (dir_le hv) i
  have g := dir_le (cut_le hc (by positivity : 0 ≤ 2*M) hv) i
  rw [change_eq,abs_mul]
  refine (mul_le_mul he ((abs_add_le _ _).trans (add_le_add h g))
    (abs_nonneg _) ((abs_nonneg _).trans he)).trans_eq ?_
  ring

theorem value_le (hM : 0 ≤ M) (hd : 0 < d) (hc : |c| ≤ 1)
    (hw : ∀ i, |(D c n *ᵥ w) i| ≤ d*M) (i : Cube n) :
    |sqAt c w i| ≤ 3*(n+1:ℝ)^2*d*M := by
  rw [sqAt,← mulVec_mulVec]
  refine (cut_le hc (by positivity : 0 ≤ d*M) hw i).trans ?_
  have hN : (n+1:ℝ) ≤ (n+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 3))
    (show 0 ≤ d*M by positivity) |>.trans_eq (by ring)

end
end Theory.KitaevCut.Barrier
