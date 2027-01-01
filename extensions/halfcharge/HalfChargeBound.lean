import HalfChargeKernel

/-!
# A uniform interval containing every possible positive second zero
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.HalfCharge
open Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

def residual (t : ℝ) (i : ℕ) (v : Cube n → ℝ) :=
  t * (v ⬝ᵥ (slopeAt t n i *ᵥ v)) +
  (1-t^2) * ((raise n i *ᵥ v) ⬝ᵥ (raise n i *ᵥ v))

theorem start_residual (t : ℝ) (v : Cube (n+1) → ℝ) :
    0 ≤ residual t 0 v := by
  let a := v ∘ Sum.inl
  let b := v ∘ Sum.inr
  have h : (T n *ᵥ a) ⬝ᵥ (T n *ᵥ a) = a ⬝ᵥ a := by
    rw [← symm_dot (site zero_lt_one _).tsym,mulVec_mulVec,(site zero_lt_one _).tsq,one_mulVec]
  have y := dot_self_nonneg ((T n *ᵥ a) - t • b)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,h,
    dotProduct_comm (T n *ᵥ a) b] at y
  rw [residual,TiltField.base,raise]
  change Cube n ⊕ Cube n → ℝ at v
  erw [fromBlocks_mulVec,fromBlocks_mulVec,dot_sum v,dot_sum]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,smul_mulVec,
    one_mulVec,dotProduct_zero,dotProduct_add,dotProduct_smul,smul_eq_mul]
  unfold a b at y
  exact y.trans_eq (by ring!)

theorem step_residual (t : ℝ) (hi : i < n) (v : Cube (n+1) → ℝ) :
    residual t (i+1) v = residual t i (v ∘ Sum.inl) + residual t i (v ∘ Sum.inr) +
      t * (if i = 0 then (2:ℝ) else 0) * ((v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)) := by
  unfold residual
  rw [TiltField.layer t hi,raise,pad]
  change Cube n ⊕ Cube n → ℝ at v
  erw [fromBlocks_mulVec,fromBlocks_mulVec,dot_sum v,dot_sum]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,
    add_mulVec,smul_mulVec,one_mulVec,neg_mulVec,neg_dotProduct,dotProduct_neg,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring!

theorem nonneg (ht : 0 < t) (hi : i < n) (v : Cube n → ℝ) :
    0 ≤ residual t i v := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact start_residual t v
    | succ i =>
      have a := Nat.lt_of_succ_lt_succ hi
      rw [step_residual t a]
      exact add_nonneg (add_nonneg (ih a _) (ih a _))
        (mul_nonneg (mul_nonneg ht.le (by split <;> norm_num)) (dot_self_nonneg _))

end
end Theory.KitaevCut.HalfCharge
