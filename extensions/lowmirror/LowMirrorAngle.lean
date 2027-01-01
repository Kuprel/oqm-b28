import LowMirrorSelect

/-!
# An orthogonal projection bounds the separation of the two kernel vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.LowMirror
open HalfCharge Turn Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

theorem length_split (hi : i < n) (v : Cube n → ℝ) :
    (raise n i *ᵥ v) ⬝ᵥ (raise n i *ᵥ v) +
      ((raise n i)ᵀ *ᵥ v) ⬝ᵥ ((raise n i)ᵀ *ᵥ v) = v ⬝ᵥ v := by
  have a := congrArg (fun A : Mat n => v ⬝ᵥ (A *ᵥ v)) (canonical hi)
  simp only [one_mulVec,add_mulVec,dotProduct_add,← mulVec_mulVec] at a
  conv_rhs => rw [← a]
  rw [add_comm]
  congr 1
  · rw [mulVec_transpose,← dotProduct_mulVec]
  · rw [dotProduct_mulVec v,vecMul_transpose]

theorem transpose_ne (hi : i < n) (hv : ∀ j, 0 < v j) :
    (raise n i)ᵀ *ᵥ v ≠ 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    intro h
    cases i with
    | zero =>
      rw [raise] at h
      erw [fromBlocks_transpose,fromBlocks_mulVec] at h
      have a := congrFun h (Sum.inl (vac n))
      simp only [transpose_zero,transpose_one,zero_mulVec,one_mulVec,zero_add,add_zero,
        Sum.elim_inl] at a
      exact (hv _).ne' a
    | succ i =>
      rw [raise,pad] at h
      erw [fromBlocks_transpose,fromBlocks_mulVec] at h
      apply ih (Nat.lt_of_succ_lt_succ hi) (v := v ∘ Sum.inl) (fun _ => hv _)
      funext j
      have a := congrFun h (Sum.inl j)
      simp only [transpose_zero,zero_mulVec,add_zero,Sum.elim_inl] at a
      exact a

theorem shorter (hi : i < n) (hv : ∀ j, 0 < v j) :
    (raise n i *ᵥ v) ⬝ᵥ (raise n i *ᵥ v) < v ⬝ᵥ v := by
  have h := (dot_self_nonneg ((raise n i)ᵀ *ᵥ v)).lt_of_ne
    (fun e => transpose_ne hi hv (dot_self_eq_zero' e.symm))
  exact (lt_add_of_pos_right _ h).trans_eq (length_split hi v)

theorem short (hi : i < n) (v : Cube n → ℝ) :
    (raise n i *ᵥ v) ⬝ᵥ (raise n i *ᵥ v) ≤ v ⬝ᵥ v :=
  le_of_le_of_eq (le_add_of_nonneg_right (dot_self_nonneg _)) (length_split hi v)

theorem angle (hu : u ⬝ᵥ u = 1) (hi : i < n) (hv : 0 < v ⬝ᵥ v)
    (ho : u ⬝ᵥ (raise n i *ᵥ v) = 0) :
    (u ⬝ᵥ (raise n i *ᵥ u))^2 * (v ⬝ᵥ v) ≤ (v ⬝ᵥ v) - (u ⬝ᵥ v)^2 := by
  let x := (v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v
  have h : (u ⬝ᵥ (raise n i *ᵥ x))^2 ≤
      (u ⬝ᵥ u) * ((raise n i *ᵥ x) ⬝ᵥ (raise n i *ᵥ x)) := by
    simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (raise n i *ᵥ x)
  rw [hu,one_mul] at h
  have g := h.trans (short hi x)
  unfold x at g
  simp only [mulVec_sub,mulVec_smul,dotProduct_sub,sub_dotProduct,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,ho,hu,dotProduct_comm v u] at g
  apply (mul_le_mul_iff_right₀ hv).mp
  linarith only [g]

end
end Theory.KitaevCut.LowMirror
