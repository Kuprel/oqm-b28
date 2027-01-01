import WeakArmTest

/-! The unnormalized Walsh transform on the bits to the left of a bond. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PartialBasis
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

noncomputable def had : ∀ m, Mat m
  | 0 => 1
  | k+1 => fromBlocks (had k) (had k) (had k) (-(had k))

noncomputable def invert : ∀ m, Mat m
  | 0 => 1
  | k+1 => fromBlocks 0 (invert k) (invert k) 0

theorem inverse_nonneg (m : ℕ) (i j : Cube m) : 0 ≤ invert m i j := by
  induction m with
  | zero => rw [invert,Matrix.one_apply]; split <;> norm_num
  | succ k h =>
    cases i <;> cases j <;>
      simp only [invert,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
        fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply] <;>
      first | exact le_rfl | apply h

theorem exchange (m : ℕ) : had m * L m = invert m * had m := by
  induction m with
  | zero => rw [had,invert,L]
  | succ k h =>
    rw [had,invert,L]
    erw [fromBlocks_multiply,fromBlocks_multiply]
    simp only [zero_mul,mul_zero,zero_add,add_zero,neg_mul,mul_neg,neg_neg,neg_zero,h]
    rfl

theorem had_square (m : ℕ) : (had m)ᵀ * had m = (2^m : ℝ) • (1 : Mat m) := by
  induction m with
  | zero => simp [had]
  | succ k h =>
    erw [had,fromBlocks_transpose]
    erw [fromBlocks_multiply]
    simp only [transpose_neg,neg_mul,mul_neg,neg_neg,h,add_neg_cancel]
    have e : (2^k : ℝ) • (1 : Mat k) + (2^k : ℝ) • (1 : Mat k) =
        (2^(k+1) : ℝ) • (1 : Mat k) := by rw [← add_smul,pow_succ,mul_two]
    rw [e]
    have f := fromBlocks_smul (2^(k+1) : ℝ) (1 : Mat k) (0 : Mat k) (0 : Mat k) (1 : Mat k)
    simp only [smul_zero,fromBlocks_one] at f
    exact f.symm

end
end Theory.KitaevCut.PartialBasis
