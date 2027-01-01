import RiseBitsRadius
import BondMomentTest

/-!
# Action of the cut field on integer vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.RiseBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits CutDot
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

open Kink OneField ReflectCut BondMoment

theorem at_flip (hj : j ≤ n) (u : V n) (x : Cube n) :
    (spin n j *ᵥ u) x = (CutBits.sign n j x : ℝ) * u (flip n j x) := by
  induction n generalizing j with
  | zero =>
    have hj' : j = 0 := by omega
    subst j
    cases x
    rw [spin,one_mulVec]
    change _ = ((1:ℤ) : ℝ) * u ()
    simp
  | succ n ih =>
    cases j with
    | zero =>
      change Cube n ⊕ Cube n → ℝ at u
      change (fromBlocks 0 1 1 0 *ᵥ u) x = _
      simp only [fromBlocks_mulVec,zero_mulVec,one_mulVec,zero_add,add_zero]
      cases x with
      | inl y =>
        change u (Sum.inr y) = ((1:ℤ) : ℝ) * u (Sum.inr y)
        simp
      | inr y =>
        change u (Sum.inl y) = ((1:ℤ) : ℝ) * u (Sum.inl y)
        simp
    | succ j =>
      have h : j ≤ n := by omega
      cases x with
      | inl y =>
        change lo (spin (n+1) (j+1) *ᵥ u) y = _
        rw [MirrorSite.spin_lo,ih h,signL,flipL]
        rfl
      | inr y =>
        change hi (spin (n+1) (j+1) *ᵥ u) y = _
        rw [MirrorSite.spin_hi,Pi.neg_apply,ih h,signR,flipR,Int.cast_neg,neg_mul]
        rfl

theorem pure (hj : j ≤ n) (v : Cube n → ℤ) :
    slope (vec v) j = ((∑ x, v x * term v j j x : ℤ) : ℝ) := by
  rw [BondMoment.slope,dotProduct,Int.cast_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [at_flip hj,term,Int.cast_mul,Int.cast_mul]
  rfl

theorem unit_sign (j : ℕ) (x : Cube n) : |(CutBits.sign n j x : ℝ)| = 1 := by
  unfold CutBits.sign
  split <;> norm_num

end
end Theory.KitaevCut.RiseBits
