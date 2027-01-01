import OneFieldAgain
import Kitaev.Cut.Dual

/-!
# The negative term lies strictly between the two ends
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.OneField
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

variable {u : Cube n → ℝ}

theorem first_pos (ht : 0 < t) (hu : Good (D t n) u s) :
    0 < u ⬝ᵥ (spin n 0 *ᵥ u) := by
  rw [first]
  have h := site ht n
  have hp := hu.pos h.neg h.conn
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro x _
  obtain ⟨y,hy⟩ := T_row h x
  exact mul_pos (hp x) (Finset.sum_pos'
    (fun z _ => mul_nonneg (h.tpos x z) (hu.nonneg z))
    ⟨y,Finset.mem_univ y,mul_pos ((h.tpos x y).lt_of_ne hy.symm) (hp y)⟩)

theorem tail (n : ℕ) : spin n n = L n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spin,ih]; rfl

theorem last_nonneg (ht : 0 < t) (hu : Good (D t n) u s) :
    0 ≤ u ⬝ᵥ (spin n n *ᵥ u) := by
  rw [tail]
  obtain ⟨H,h⟩ := exists_dual t n
  exact h.expect ht hu (site ht n).tpos h.right

theorem negative (ht : 0 < t) (hu : Good (D t n) u 0)
    (hz : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    ∃ i, 0 < i ∧ i < n ∧ u ⬝ᵥ (spin n i *ᵥ u) < 0 := by
  by_contra! bad
  have h0 := first_pos ht hu
  have h1 := last_nonneg ht hu
  rw [← total, sum_mulVec,dotProduct_sum] at hz
  refine hz.not_gt (Finset.sum_pos' ?_ ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),h0⟩)
  intro j hj
  have b : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases b.eq_or_lt with rfl | b
  · exact h1
  rcases Nat.eq_zero_or_pos j with rfl | h
  · exact h0.le
  exact bad j h b

end
end Theory.KitaevCut.OneField
