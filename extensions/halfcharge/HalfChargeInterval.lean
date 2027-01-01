import HalfChargeBound

/-!
# Strict bounds for a positive eigenvector and a negative eigenvalue
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.HalfCharge
open Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

theorem strict_residual (ht : 0 < t) (hp : 0 < i) (hi : i < n)
    (hv : ∀ j, 0 < v j) : 0 < residual t i v := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      have a := Nat.lt_of_succ_lt_succ hi
      rw [step_residual t a]
      have h : 0 < (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) :=
        Finset.sum_pos (fun _ _ => mul_pos (hv _) (hv _)) Finset.univ_nonempty
      by_cases he : i = 0
      · rw [ite_eq_left he]
        exact add_pos_of_nonneg_of_pos (add_nonneg (nonneg ht a _) (nonneg ht a _))
          (mul_pos (mul_pos ht (by norm_num)) h)
      · rw [ite_eq_right he,mul_zero,zero_mul,add_zero]
        exact add_pos (ih (by omega) a (fun _ => hv _)) (ih (by omega) a (fun _ => hv _))

theorem identity (ht : 0 < t) (hv : chargeAt t r n i *ᵥ v = 0) :
    residual t i v =
    (1-t^2-t*r) * ((raise n i *ᵥ v) ⬝ᵥ (raise n i *ᵥ v)) := by
  have h := equation.mp hv
  have g : raise n i *ᵥ (D t n *ᵥ v) = 0 := by
    rw [h,mulVec_smul,mulVec_mulVec,nil,zero_mulVec,smul_zero]
  rw [residual,slopeAt,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,g,add_zero,
    symm_dot (site ht n).dsym,h,smul_dotProduct,smul_eq_mul]
  ring

theorem range_bound (ht : 0 < t) (hp : 0 < i) (hi : i < n)
    (hv : ∀ j, 0 < v j) (he : chargeAt t r n i *ᵥ v = 0) :
    t * r < 1 - t^2 := by
  have h := strict_residual ht hp hi hv
  rw [identity ht he] at h
  exact sub_pos.mp (pos_of_mul_pos_left h (dot_self_nonneg _))

end
end Theory.KitaevCut.HalfCharge
