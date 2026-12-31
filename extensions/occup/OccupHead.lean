import TurnBounds

/-!
# The cost of flipping the first bit
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Occup
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def gap (u : Cube n → ℝ) := u ⬝ᵥ u - u ⬝ᵥ (T n *ᵥ u)

theorem gap_empty (u : Cube 0 → ℝ) : gap u = 0 := by
  unfold gap
  rw [T, one_mulVec,sub_self]

theorem split_flip {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι ⊕ ι → ℝ) :
    u ⬝ᵥ ((fromBlocks 0 1 1 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *ᵥ u) =
      2*((u ∘ Sum.inl) ⬝ᵥ (u ∘ Sum.inr)) := by
  rw [fromBlocks_mulVec,dot_sum]
  simp only [zero_mulVec,one_mulVec,zero_add,add_zero,Sum.elim_comp_inl,Sum.elim_comp_inr]
  rw [dotProduct_comm (u ∘ Sum.inr),two_mul]

theorem norm_split (u : Cube (n+1) → ℝ) :
    u ⬝ᵥ u = kept u ⬝ᵥ kept u + added u ⬝ᵥ added u := dot_sum u u

theorem gap_step (u : Cube (n+1) → ℝ) :
    gap u = ∑ x, (kept u x - added u x)^2 := by
  have e : u ⬝ᵥ (T (n+1) *ᵥ u) = 2*(kept u ⬝ᵥ added u) :=
    split_flip (ι := Cube n) u
  rw [gap,norm_split,e]
  unfold dotProduct
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem gap_nn (u : Cube n → ℝ) : 0 ≤ gap u := by
  cases n with
  | zero => rw [gap_empty]
  | succ n => rw [gap_step]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem gap_le {u : Cube n → ℝ} (hu : ∀ x, 0 ≤ u x) : gap u ≤ u ⬝ᵥ u := by
  cases n with
  | zero =>
    rw [gap_empty]
    exact dot_self_nonneg _
  | succ n =>
    have h : 0 ≤ kept u ⬝ᵥ added u := sum_nonneg fun _ _ => mul_nonneg (hu _) (hu _)
    exact sub_le_self _ (le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h)
      (le_of_eq (split_flip (ι := Cube n) u).symm))

theorem gap_lt {u : Cube n → ℝ} (hu : ∀ x, 0 < u x) : gap u < u ⬝ᵥ u := by
  cases n with
  | zero =>
    rw [gap_empty]
    exact sum_pos (fun _ _ => mul_pos (hu _) (hu _)) univ_nonempty
  | succ n =>
    have h : 0 < kept u ⬝ᵥ added u :=
      sum_pos (fun _ _ => mul_pos (hu _) (hu _)) univ_nonempty
    exact sub_lt_self _ (lt_of_lt_of_eq (mul_pos (by norm_num : (0:ℝ) < 2) h)
      (split_flip (ι := Cube n) u).symm)

end
end Theory.KitaevCut.Occup
