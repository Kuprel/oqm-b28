import OneFieldStep

/-!
# Unit directions and their sum
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.OneField
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem symm (n i : ℕ) : (spin n i)ᵀ = spin n i := by
  induction n generalizing i with
  | zero => simp [spin]
  | succ n ih =>
    cases i with
    | zero => rw [first]; exact (site zero_lt_one _).tsym
    | succ i =>
      change (fromBlocks (spin n i) 0 0 (-spin n i))ᵀ =
        fromBlocks (spin n i) 0 0 (-spin n i)
      rw [fromBlocks_transpose]
      simp [ih]

theorem square (n i : ℕ) : spin n i * spin n i = 1 := by
  induction n generalizing i with
  | zero => simp [spin]
  | succ n ih =>
    cases i with
    | zero => rw [first]; exact (site zero_lt_one _).tsq
    | succ i =>
      change fromBlocks (spin n i) 0 0 (-spin n i) * fromBlocks (spin n i) 0 0 (-spin n i)
        = (1 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      rw [fromBlocks_multiply,← fromBlocks_one]
      simp [ih]

theorem norm (i : ℕ) (v : Cube n → ℝ) :
    (spin n i *ᵥ v) ⬝ᵥ (spin n i *ᵥ v) = v ⬝ᵥ v := by
  rw [← symm_dot (symm n i),mulVec_mulVec,square,one_mulVec]

theorem vac_nonneg (n i : ℕ) (x : Cube n) : 0 ≤ spin n i (vac n) x := by
  induction n generalizing i with
  | zero => exact (site zero_lt_one 0).tpos (vac 0) x
  | succ n ih =>
    cases i with
    | zero => rw [first]; exact (site zero_lt_one _).tpos _ _
    | succ i =>
      cases x with
      | inl x => exact ih i x
      | inr x => exact le_rfl

theorem pad_sum (n : ℕ) (f : ℕ → Mat n) (s : Finset ℕ) :
    ∑ i ∈ s, pad (f i) = pad (∑ i ∈ s, f i) := by
  change (∑ i ∈ s, (fromBlocks (f i) 0 0 (-f i) :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)) =
    fromBlocks (∑ i ∈ s, f i) 0 0 (-(∑ i ∈ s, f i))
  ext (x|x) (y|y) <;> simp [Matrix.sum_apply,Finset.sum_neg_distrib]

theorem total (n : ℕ) : ∑ i ∈ Finset.range (n+1), spin n i = direction n := by
  induction n with
  | zero => simp [spin,direction_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ',first]
    simp only [spin,pad_sum,ih]
    change fromBlocks (direction n) 0 0 (-direction n) +
      (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) =
        fromBlocks (direction n) 1 1 (-direction n)
    rw [fromBlocks_add]
    simp

end
end Theory.KitaevCut.OneField
