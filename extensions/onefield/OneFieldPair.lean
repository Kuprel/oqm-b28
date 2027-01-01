import OneFieldSpin

/-!
# A uniform lower bound for the field anticommutator
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.OneField
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem twice (A B : Mat n) (h : Aᵀ = A) (k : Bᵀ = B) (v : Cube n → ℝ) :
    2 * ((A *ᵥ v) ⬝ᵥ (B *ᵥ v)) = v ⬝ᵥ ((A * B + B * A) *ᵥ v) := by
  rw [add_mulVec,dotProduct_add,← mulVec_mulVec,← mulVec_mulVec,symm_dot h v (B *ᵥ v),symm_dot k v (A *ᵥ v),
    dotProduct_comm (B *ᵥ v),two_mul]

theorem orthogonal (n i : ℕ) :
    T (n+1) * spin (n+1) (i+1) + spin (n+1) (i+1) * T (n+1) = 0 := by
  have h (A : Mat n) :
      (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *
        fromBlocks A 0 0 (-A) + fromBlocks A 0 0 (-A) *
        (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) = 0 := by
    rw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add]
    simp
  exact h (spin n i)

theorem lead (i : ℕ) (u : Cube n → ℝ) :
    0 ≤ (T n *ᵥ u) ⬝ᵥ (spin n i *ᵥ u) := by
  cases n with
  | zero => exact dot_self_nonneg _
  | succ n =>
    cases i with
    | zero => rw [first]; exact dot_self_nonneg _
    | succ i =>
      have h := twice (T (n+1)) (spin (n+1) (i+1))
        (site zero_lt_one _).tsym (symm _ _) u
      rw [orthogonal,zero_mulVec,dotProduct_zero] at h
      linarith

theorem start (ht : 0 < t) (u : Cube n → ℝ) :
    (t-1) * (u ⬝ᵥ u) ≤ (D t n *ᵥ u) ⬝ᵥ (T n *ᵥ u) := by
  have h := site ht n
  have z := twice (D t n) (T n) h.dsym h.tsym u
  rw [h.anti, smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_smul,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,smul_eq_mul] at z
  linarith only [z,h.jle u]

theorem lower (ht : 0 < t) (i : ℕ) (u : Cube n → ℝ) :
    (t-1) * (u ⬝ᵥ u) ≤ (D t n *ᵥ u) ⬝ᵥ (spin n i *ᵥ u) := by
  induction n generalizing i with
  | zero => exact start ht u
  | succ n ih =>
    cases i with
    | zero => rw [first]; exact start ht u
    | succ i =>
      change Cube n ⊕ Cube n → ℝ at u
      change (t-1) * (u ⬝ᵥ u) ≤ (P t 1 (D t n) (T n) *ᵥ u) ⬝ᵥ
        ((fromBlocks (spin n i) 0 0 (-spin n i) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ u)
      rw [P,fromBlocks_mulVec,fromBlocks_mulVec,dot_sum u u,dot_sum]
      simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,
        one_mul,smul_mulVec,one_mulVec,sub_mulVec,neg_mulVec,add_dotProduct,sub_dotProduct,
        neg_dotProduct,dotProduct_neg,smul_dotProduct,smul_eq_mul]
      have z := symm_dot (symm n i) (u ∘ Sum.inr) (u ∘ Sum.inl)
      rw [dotProduct_comm (spin n i *ᵥ (u ∘ Sum.inr))] at z
      rw [z]
      linarith only [ih i (u ∘ Sum.inl),ih i (u ∘ Sum.inr),lead i (u ∘ Sum.inr)]

end
end Theory.KitaevCut.OneField
