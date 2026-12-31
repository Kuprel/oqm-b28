import PascalLimit

/-!
# Strict positivity from idle paths and strict loss after two resets
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Polynomial

theorem moves_pos (u : Config n) (i : Fin (n+3)) (hu : u.1 i ≠ 0)
    (w : Config n → ℕ) (hw : 0 < w u) (hj : j ≤ k) :
    0 < (moves w k u).coeff j := by
  induction k generalizing j with
  | zero =>
    rw [show j=0 by omega,moves,coeff_C_zero]
    exact hw
  | succ k ih =>
    rw [moves,finsetSum_coeff]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun l : Fin (n+3) =>
      (update (u.1 l) (moves w k u) (moves w k (turn l u))).coeff j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [update,ite_eq_right hu,coeff_add]
    cases j with
    | zero => exact lt_of_lt_of_le (ih (by omega : 0 ≤ k)) (Nat.le_add_right _ _)
    | succ j =>
      rw [coeff_X_mul,coeff_add]
      exact lt_of_lt_of_le (ih (by omega : j ≤ k))
        ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))

theorem empty_one (n : ℕ) : (point (0 : Fin (n+3))).1 1 ≠ 0 := by
  change flip (0 : Fin (n+3)) (vac n) 1 ≠ 0
  rw [flip_other (one_ne_zero : (1 : Fin (n+3)) ≠ 0)]
  exact one_ne_zero

theorem count_pos (n : ℕ) (hj : j ≤ k) : 0 < allCount n k j := by
  rw [allCount,free,finsetSum_coeff]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun u : Config n =>
    (moves (fun _ => 1) k u).coeff j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (point 0)))
  exact moves_pos _ _ (empty_one n) _ Nat.one_pos hj

theorem ends_pos (n : ℕ) (hj : j ≤ k) : 0 < ends n k j := by
  rw [ends,pinned,finsetSum_coeff]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i : Fin (n+3) =>
    (moves (targets n) k (point i)).coeff j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
  exact moves_pos _ _ (empty_one n) _ (by rw [targets_point];decide) hj

theorem strict_cap (n k j : ℕ) :
    allCount n (k+1) (j+2) < 2^(n+2)*(n+3)^(k+1)*ways (k+1) (j+2) := by
  by_cases hj : j ≤ k
  · have he := Nat.mul_pos (by positivity : 0 < 2^(n+2)) (ends_pos n hj)
    rw [show j+2 = (j+1)+1 by rfl,ways_add]
    refine lt_of_lt_of_le (Nat.lt_add_of_pos_right he) ?_
    rw [recurrence]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (cap n k (j+2)))
      (cap n (k+1) (j+1))).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)
  rw [high n (by omega : k+1 < j+2)]
  exact Nat.mul_pos (by positivity) (ways_pos (by omega) _)

end
end Theory.KitaevPauli.Ring.Pascal
