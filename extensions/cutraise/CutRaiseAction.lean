import CutBlocksRoot

/-!
# Splitting the parameter direction into a triangular involution and its transpose
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Raising
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n k c : ℕ} {u v : Cube n → ℝ} {s t a b : ℝ}
variable {w y z : Cube n → ℤ} {p h m : ℤ}

/-- Twice the alternating creation operator, plus parity. -/
noncomputable def op : ∀ n, Mat n
  | 0 => 1
  | n+1 => (fromBlocks (op n) 0 (2 • (1 : Mat n)) (-(op n)) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

theorem square (n : ℕ) : op n * op n = 1 := by
  induction n with
  | zero => simp [op]
  | succ n ih =>
    change (fromBlocks (op n) 0 (2 • (1 : Mat n)) (-(op n)) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *
      fromBlocks (op n) 0 (2 • (1 : Mat n)) (-(op n)) = 1
    rw [fromBlocks_multiply]
    simp only [two_smul,add_mul,mul_add,mul_one,one_mul,mul_zero,zero_mul,
      zero_add,add_zero,mul_neg,neg_mul,neg_neg,ih]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]

theorem split (n : ℕ) : op n + (op n)ᵀ = 2 • direction n := by
  induction n with
  | zero => simp [op,direction_zero,two_smul]
  | succ n ih =>
    change (fromBlocks (op n) 0 (2 • (1 : Mat n)) (-(op n)) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) +
      (fromBlocks (op n) 0 (2 • (1 : Mat n)) (-(op n)))ᵀ =
      2 • fromBlocks (direction n) 1 1 (-direction n)
    rw [fromBlocks_transpose]
    simp only [two_smul] at ih ⊢
    simp only [fromBlocks_add,transpose_add,transpose_zero,transpose_one,zero_add,
      add_zero,transpose_neg,← neg_add,ih]
    erw [two_smul,fromBlocks_add,neg_add]

theorem pair (u v : Cube n → ℝ) :
    u ⬝ᵥ (op n *ᵥ v) + v ⬝ᵥ (op n *ᵥ u) = 2 * (u ⬝ᵥ (direction n *ᵥ v)) := by
  have h := congrArg (fun A : Mat n => u ⬝ᵥ (A *ᵥ v)) (split n)
  change u ⬝ᵥ ((op n + (op n)ᵀ) *ᵥ v) = u ⬝ᵥ ((2 • direction n) *ᵥ v) at h
  rw [add_mulVec,dotProduct_add,dotProduct_mulVec u (op n)ᵀ,
    ← mulVec_transpose,transpose_transpose,
    smul_mulVec,dotProduct_smul,two_smul] at h
  rw [dotProduct_comm v]
  linarith

theorem diagonal (u : Cube n → ℝ) :
    u ⬝ᵥ (op n *ᵥ u) = u ⬝ᵥ (direction n *ᵥ u) := by linarith [pair u u]

theorem left (u : Cube (n+1) → ℝ) (i : Cube n) :
    (op (n+1) *ᵥ u) (Sum.inl i) = (op n *ᵥ (u ∘ Sum.inl)) i := by
  rw [op]
  erw [fromBlocks_mulVec]
  simp only [Sum.elim_inl,zero_mulVec,add_zero]
  rfl

theorem right (u : Cube (n+1) → ℝ) (i : Cube n) :
    (op (n+1) *ᵥ u) (Sum.inr i) = 2 * u (Sum.inl i) - (op n *ᵥ (u ∘ Sum.inr)) i := by
  rw [op]
  erw [fromBlocks_mulVec]
  simp only [Sum.elim_inr,neg_mulVec,add_mulVec,one_mulVec,Pi.add_apply,
    Pi.neg_apply,two_smul,sub_eq_add_neg,two_mul]
  rfl

theorem anchor (u : Cube n → ℝ) : (op n *ᵥ u) (vac n) = u (vac n) := by
  induction n with
  | zero => simp [op]
  | succ n ih => exact (left u (vac n)).trans (ih (u ∘ Sum.inl))

end
end Theory.KitaevCut.Raising
