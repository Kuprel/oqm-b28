import TurnChain

/-!
# Summability of the boundary overlaps and of the relative increments
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

variable {z₀ : ℕ → ℝ}

theorem Chain.variation (h : Chain N b z₀) : Summable (fun j => z₀ (j+1) - z₀ j) := by
  refine summable_of_sum_range_le (c := 1-z₀ 0)
    (fun j => sub_nonneg.mpr (h.grows j.lt_succ_self).le) ?_
  intro j
  rw [Finset.sum_range_sub]
  exact by linarith [h.bounded j]

theorem Chain.relative (h : Chain N b z₀) :
    Summable (fun j => (z₀ (j+1)-z₀ j) / z₀ (j+1)) := by
  have pos := (h.root 0).1
  refine Summable.of_nonneg_of_le (fun j =>
    div_nonneg (sub_nonneg.mpr (h.grows j.lt_succ_self).le) (h.root (j+1)).1.le)
      ?_ (h.variation.mul_left (1 / z₀ 0))
  intro j
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (h.grows j.lt_succ_self).le)
    pos (h.grows.monotone (Nat.zero_le _))

variable {u : ∀ j, Cube (N+j) → ℝ}

theorem Chain.boundary_estimate (h : Chain N b z₀)
    (hu : ∀ j, Good (D (z₀ j) (N+j)) (u j) 0) (j : ℕ) :
    boundary (u j) (u (j+1)) / weight (N+j) ≤ 6/(z₀ 0)^2 * (z₀ (j+1)-z₀ j) := by
  have h0 := (h.root 0).1
  have hj := (h.root j).1
  have hk := (h.root (j+1)).1
  have pos := boundary_pos hj hk (hu j) (hu (j+1))
  have cmp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le
    (h.grows.monotone (Nat.zero_le (j+1))) 2) pos.le
  have val := cmp.trans (boundary_bound hj (h.grows j.lt_succ_self)
    (h.bounded (j+1)) (hu j) (hu (j+1)))
  rw [div_le_iff₀ (weight_pos _),div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa only [mul_comm (boundary _ _) _] using val

theorem Chain.summable_boundary (h : Chain N b z₀)
    (hu : ∀ j, Good (D (z₀ j) (N+j)) (u j) 0) :
    Summable (fun j => boundary (u j) (u (j+1)) / weight (N+j)) :=
  Summable.of_nonneg_of_le (fun j => div_nonneg
    (boundary_pos (h.root j).1 (h.root (j+1)).1 (hu j) (hu (j+1))).le (weight_pos _).le)
      (h.boundary_estimate hu) (h.variation.mul_left _)

theorem not_summable_shift (N : ℕ) :
    ¬ Summable (fun j : ℕ => (1 : ℝ) / ((N+j : ℕ)+1:ℝ)) := by
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (N+1)).mp
  simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using h

end
end Theory.KitaevCut.Turn
