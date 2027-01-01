import WeakBondLift

/-! Removing the bond gives a lower bound at both of its ends. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakBond
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap


theorem field_step (A : Mat n) (i : ℕ) (v : V (n+1)) :
    (A *ᵥ lo v) ⬝ᵥ (spin n i *ᵥ lo v) + (A *ᵥ hi v) ⬝ᵥ (spin n i *ᵥ hi v) ≤
      (P t 1 A (T n) *ᵥ v) ⬝ᵥ (spin (n+1) (i+1) *ᵥ v) := by
  change Cube n ⊕ Cube n → ℝ at v
  change _ ≤ (P t 1 A (T n) *ᵥ v) ⬝ᵥ
    ((fromBlocks (spin n i) 0 0 (-spin n i) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ v)
  rw [P,fromBlocks_mulVec,fromBlocks_mulVec,dot_sum]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,lo,hi,
    one_mul,smul_mulVec,one_mulVec,sub_mulVec,neg_mulVec,add_dotProduct,sub_dotProduct,
    neg_dotProduct,dotProduct_neg,smul_dotProduct,smul_eq_mul]
  have z := symm_dot (OneField.symm n i) (v ∘ Sum.inr) (v ∘ Sum.inl)
  rw [dotProduct_comm (spin n i *ᵥ (v ∘ Sum.inr))] at z
  rw [z]
  have p := OneField.lead (n := n) i (v ∘ Sum.inr)
  linarith! only [p]

theorem left_front (ht : 0 < t) (v : V (n+1)) :
    t * (v ⬝ᵥ v) = (link t 0 (n+1) 0 *ᵥ v) ⬝ᵥ (spin (n+1) 0 *ᵥ v) := by
  have sym : (link t 0 (n+1) 0)ᵀ = link t 0 (n+1) 0 := by
    rw [link,transpose_add,transpose_smul,(site ht (n+1)).dsym,skip_symm]
  have z := twice _ _ sym (site ht (n+1)).tsym v
  rw [front_anti ht,zero_smul,sub_zero,smul_mulVec,smul_mulVec,one_mulVec,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at z
  rw [OneField.first]
  linarith only [z]

theorem right_front (ht : 0 < t) (v : V (n+1)) :
    t * (v ⬝ᵥ v) ≤ (link t 0 (n+1) 0 *ᵥ v) ⬝ᵥ (spin (n+1) 1 *ᵥ v) := by
  change Cube n ⊕ Cube n → ℝ at v
  rw [front,sub_zero,add_zero]
  change t * (v ⬝ᵥ v) ≤ _ ⬝ᵥ
    ((fromBlocks (spin n 0) 0 0 (-spin n 0) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ v)
  erw [fromBlocks_mulVec,fromBlocks_mulVec,dot_sum v v,dot_sum]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,
    smul_mulVec,one_mulVec,neg_mulVec,add_dotProduct,neg_dotProduct,dotProduct_neg,
    smul_dotProduct,smul_eq_mul,changeField,one_smul,add_mulVec,OneField.norm]
  have z := symm_dot (OneField.symm n 0) (v ∘ Sum.inr) (v ∘ Sum.inl)
  rw [dotProduct_comm (spin n 0 *ᵥ (v ∘ Sum.inr))] at z
  rw [z]
  linarith only [OneField.lower ht 0 (v ∘ Sum.inl),OneField.lower ht 0 (v ∘ Sum.inr)]

theorem both (ht : 0 < t) (idx : i < n) (v : V n) :
    t * (v ⬝ᵥ v) ≤ (link t 0 n i *ᵥ v) ⬝ᵥ (spin n i *ᵥ v) ∧
    t * (v ⬝ᵥ v) ≤ (link t 0 n i *ᵥ v) ⬝ᵥ (spin n (i+1) *ᵥ v) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact ⟨(left_front ht v).le,right_front ht v⟩
    | succ i =>
      have g := ih (Nat.lt_of_succ_lt_succ idx) (lo v)
      have k := ih (Nat.lt_of_succ_lt_succ idx) (hi v)
      have eq : v ⬝ᵥ v = lo v ⬝ᵥ lo v + hi v ⬝ᵥ hi v := dot_sum v v
      rw [behind,eq,mul_add]
      exact ⟨(add_le_add g.1 k.1).trans (field_step _ _ v),
        (add_le_add g.2 k.2).trans (field_step _ _ v)⟩

end
end Theory.KitaevCut.WeakBond
