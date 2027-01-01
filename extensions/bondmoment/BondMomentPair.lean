import BondMomentStep

/-!
# Expansion of the bond term into two branches
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.BondMoment
open ReflectCut OneField Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem split (t : ℝ) (n i : ℕ) :
    let A := D t n * spin n i + spin n i * D t n
    let B := T n * spin n i + spin n i * T n
    D t (n+1) * spin (n+1) (i+1) + spin (n+1) (i+1) * D t (n+1) =
      (fromBlocks A 0 0 (A + (2 : ℝ) • B) :
        Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  dsimp only
  change P t 1 (D t n) (T n) * fromBlocks (spin n i) 0 0 (-spin n i) +
    fromBlocks (spin n i) 0 0 (-spin n i) * P t 1 (D t n) (T n) = _
  rw [P,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add]
  congr 1 <;> simp only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,mul_neg,
    neg_mul,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul] <;> module

theorem first_link (ht : 0 < t) (u : V (n+1)) :
    link t u 0 = 4 * (lo u ⬝ᵥ ((1-J n) *ᵥ hi u)) := by
  have hs : (J n)ᵀ = J n := by
    cases n with
    | zero => simp [J]
    | succ k =>
      change (fromBlocks 0 (T k) (T k) 0 : Matrix (Cube k ⊕ Cube k) (Cube k ⊕ Cube k) ℝ)ᵀ =
        fromBlocks 0 (T k) (T k) 0
      rw [fromBlocks_transpose]
      simp only [transpose_zero,(site ht k).tsym]
  unfold link slope
  rw [split,OneField.first,OneField.first,(site ht n).anti,(site ht n).tsq]
  change Cube n ⊕ Cube n → ℝ at u
  unfold lo hi
  change ((fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ u) ⬝ᵥ
    (fromBlocks ((2 : ℝ) • (t • 1 - J n)) 0 0
      ((2 : ℝ) • (t • 1 - J n) + (2 : ℝ) • (1 + 1)) *ᵥ u) -
    2 * t * (u ⬝ᵥ (fromBlocks 0 1 1 0 *ᵥ u)) = _
  rw [fromBlocks_mulVec,fromBlocks_mulVec,dot_sum,
    dot_sum u]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero,one_mulVec,
    add_mulVec,smul_mulVec,sub_mulVec,dotProduct_smul,dotProduct_sub,
    dotProduct_add,smul_eq_mul]
  rw [symm_dot hs (u ∘ Sum.inr) (u ∘ Sum.inl),
    dotProduct_comm (J n *ᵥ (u ∘ Sum.inr)),dotProduct_comm (u ∘ Sum.inr) (u ∘ Sum.inl)]
  ring_nf
  rfl

end
end Theory.KitaevCut.BondMoment
