import OneFieldInside

/-!
# Strict range of the field change at an interior site
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.OneField
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem sharp (ht : 0 < t) (hi : 0 < i) (hn : i ≤ n) (u : Cube n → ℝ)
    (hu : ∀ x, 0 < u x) :
    (t-1) * (u ⬝ᵥ u) < (D t n *ᵥ u) ⬝ᵥ (spin n i *ᵥ u) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      change Cube n ⊕ Cube n → ℝ at u
      change (t-1) * (u ⬝ᵥ u) < (P t 1 (D t n) (T n) *ᵥ u) ⬝ᵥ
        ((fromBlocks (spin n i) 0 0 (-spin n i) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ u)
      rw [P,fromBlocks_mulVec,fromBlocks_mulVec,dot_sum u u,dot_sum]
      simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,
        one_mul,smul_mulVec,one_mulVec,sub_mulVec,neg_mulVec,add_dotProduct,sub_dotProduct,
        neg_dotProduct,dotProduct_neg,smul_dotProduct,smul_eq_mul]
      have z := symm_dot (symm n i) (u ∘ Sum.inr) (u ∘ Sum.inl)
      rw [dotProduct_comm (spin n i *ᵥ (u ∘ Sum.inr))] at z
      rw [z]
      rcases Nat.eq_zero_or_pos i with rfl | h
      · have h1 : 0 < (u ∘ Sum.inr) ⬝ᵥ (u ∘ Sum.inr) :=
          Finset.sum_pos (fun _ _ => mul_pos (hu _) (hu _)) Finset.univ_nonempty
        have e : (T n *ᵥ (u ∘ Sum.inr)) ⬝ᵥ (spin n 0 *ᵥ (u ∘ Sum.inr)) =
            (u ∘ Sum.inr) ⬝ᵥ (u ∘ Sum.inr) := by rw [← first,norm]
        rw [e]
        linarith only [lower ht 0 (u ∘ Sum.inl),lower ht 0 (u ∘ Sum.inr),h1]
      · have hh := ih h (Nat.le_of_succ_le_succ hn) (u ∘ Sum.inl) (fun _ => hu _)
        linarith only [hh,lower ht i (u ∘ Sum.inr),lead i (u ∘ Sum.inr)]

theorem strict_bound (ht : 0 < t) (hr : 0 < r) (hi : 0 < i) (hn : i ≤ n)
    {v : Cube n → ℝ} (hv : Good (changeField t r n i) v 0) :
    r < 1-t := by
  obtain ⟨_,_,g⟩ := site_change ht hr.le n i
  have h := sharp ht hi hn v (hv.pos g.neg g.conn)
  rw [hv.unit,mul_one] at h
  have w := congrArg (fun x => x ⬝ᵥ (spin n i *ᵥ v)) hv.eig
  rw [changeField,add_mulVec,smul_mulVec,zero_smul,zero_dotProduct,add_dotProduct,smul_dotProduct,
    smul_eq_mul,norm,hv.unit,mul_one] at w
  linarith only [h,w]

end
end Theory.KitaevCut.OneField
