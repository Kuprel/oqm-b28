import PrefixLocal

/-!
# Summing the site vectors and their squared norms
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem up_sum (A : ℕ → Mat n) (m : ℕ) :
    (∑ i ∈ range m, up (A i)) = up (∑ i ∈ range m, A i) := by
  induction m with
  | zero => rw [range_zero,sum_empty,sum_empty]; exact lift_zero.symm
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    exact (lift_add _ _).symm

theorem spin_sum (n : ℕ) : (∑ i ∈ range (n+1), spin n i) = direction n := by
  induction n with
  | zero =>
    rw [show 0+1 = (1 : ℕ) by rfl,sum_range_one,spin_start,direction_zero]
    rfl
  | succ n ih =>
    rw [sum_range_succ',spin_start]
    simp only [spin_next,up_sum,ih]
    have aux {ι : Type} [DecidableEq ι] (B : Sq ι) :
        lift B + fromBlocks 0 1 1 0 = fromBlocks B 1 1 (-B) := by
      simp [lift,fromBlocks_add]
    exact aux (direction n)

theorem axis_sum (u : Vec n) : (∑ i ∈ range (n+1), axis u i) = direction n *ᵥ u := by
  unfold axis
  rw [← Matrix.sum_mulVec,spin_sum]

theorem signal (u : Vec n) :
    (∑ i ∈ range (n+1), u ⬝ᵥ axis u i) = u ⬝ᵥ (direction n *ᵥ u) := by
  rw [← dotProduct_sum,axis_sum]

variable {u : Vec n}

theorem pythagoras {y : ℕ → Vec n} (hy : ∀ i j, i < j → j ≤ n → y i ⬝ᵥ y j = 0) :
    (∑ i ∈ range (n+1), y i) ⬝ᵥ (∑ i ∈ range (n+1), y i) =
      ∑ i ∈ range (n+1), y i ⬝ᵥ y i := by
  rw [sum_dotProduct]
  refine sum_congr rfl fun i hi => ?_
  rw [dotProduct_sum,sum_eq_single i]
  · intro j hj hji
    rcases lt_or_gt_of_ne hji with h|h
    · exact (dotProduct_comm _ _).trans (hy j i h (Nat.le_of_lt_succ (mem_range.mp hi)))
    exact hy i j h (Nat.le_of_lt_succ (mem_range.mp hj))
  · exact fun h => (h hi).elim

theorem bessel (ht : 0 < t) (hu : Good (D t n) u 0) (A B : ℕ → ℝ)
    (y : ℕ → Vec n) (hy : ∀ i, y i = plane t u i (A i) (B i)) :
    (∑ i ∈ range (n+1), (2*(u ⬝ᵥ y i) - y i ⬝ᵥ y i)) ≤ 1 := by
  have h := dot_self_nonneg (u - ∑ i ∈ range (n+1), y i)
  have hyo : ∀ i j, i < j → j ≤ n → y i ⬝ᵥ y j = 0 := by
    intro i j hij hj
    rw [hy,hy]
    exact orthogonal ht hu hij hj _ _ _ _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hu.unit,dotProduct_comm _ u,
    pythagoras hyo,dotProduct_sum] at h
  rw [sum_sub_distrib,← mul_sum]
  linarith only [h]

end
end Theory.KitaevCut.Prefix
