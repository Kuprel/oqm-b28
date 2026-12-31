import OccupRows

/-!
# Signed expectation at the left endpoint of the affine family
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Occup
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem alternating_step (u : Cube (n+1) → ℝ) :
    alternating u = alternating (kept u) - alternating (added u) + gap (added u) := by
  rw [← padded (kept u) (Nat.le_succ n)]
  unfold alternating
  rw [sum_range_succ',sum_range_succ' (fun j => (-1:ℝ)^j * charge n (kept u) j)]
  simp only [pow_zero,one_mul,charge_head,charge_step,mul_add,sum_add_distrib]
  have h : (∑ j ∈ range n, (-1:ℝ)^(j+1) * charge n (added u) j) =
      -∑ j ∈ range n, (-1:ℝ)^j * charge n (added u) j := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
  rw [h]
  ring

theorem base_split {ι : Type} [Fintype ι] [DecidableEq ι] (A L : Matrix ι ι ℝ)
    (u : ι ⊕ ι → ℝ) :
    u ⬝ᵥ (P 0 1 A L *ᵥ u) =
      (u ∘ Sum.inl) ⬝ᵥ (A *ᵥ (u ∘ Sum.inl)) -
      (u ∘ Sum.inr) ⬝ᵥ (A *ᵥ (u ∘ Sum.inr)) -
      2*((u ∘ Sum.inr) ⬝ᵥ (L *ᵥ (u ∘ Sum.inr))) := by
  rw [P,fromBlocks_mulVec,dot_sum]
  simp only [mul_zero,zero_smul,zero_mulVec,zero_add,add_zero,Sum.elim_comp_inl,
    Sum.elim_comp_inr,sub_mulVec,neg_mulVec,smul_mulVec,dotProduct_sub,
    dotProduct_neg,dotProduct_smul,smul_eq_mul]
  ring

theorem base_value (u : Cube n → ℝ) :
    u ⬝ᵥ (D 0 n *ᵥ u) = -(u ⬝ᵥ u) + 2*alternating u := by
  induction n with
  | zero => simp [D,alternating,neg_mulVec]
  | succ n ih =>
    have h : u ⬝ᵥ (D 0 (n+1) *ᵥ u) =
        kept u ⬝ᵥ (D 0 n *ᵥ kept u) - added u ⬝ᵥ (D 0 n *ᵥ added u) -
        2*(added u ⬝ᵥ (T n *ᵥ added u)) := base_split (D 0 n) (T n) u
    rw [h,ih,ih,norm_split,alternating_step,gap]
    ring

theorem slope_value {u : Cube n → ℝ} (hu : Good (D t n) u s) :
    t * (u ⬝ᵥ (direction n *ᵥ u)) = s + 1 - 2*alternating u := by
  have h := congrArg (fun x => u ⬝ᵥ x) hu.eig
  rw [affine t 0,sub_zero,add_mulVec,smul_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,base_value,hu.unit] at h
  linarith

end
end Theory.KitaevCut.Occup
