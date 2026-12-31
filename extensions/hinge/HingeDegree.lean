import HingePairs

/-!
# The exact polynomial degree needed in the midpoint test
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Hinge
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Polynomial

theorem times_degree (M : Count n) (v : Colors n) (hv : ∀ x, (v x).natDegree ≤ k)
    (x : Cube n) : (times M v x).natDegree ≤ k := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro y _
  apply natDegree_mul_le.trans
  simpa only [natDegree_C,zero_add] using hv y

theorem half_degree (n k : ℕ) (x : Cube n) : (half n k x).natDegree ≤ k := by
  induction k generalizing x with
  | zero => simp [half]
  | succ k ih =>
    rw [half]
    apply natDegree_add_le_of_degree_le ((times_degree _ _ ih _).trans (Nat.le_succ k))
    apply natDegree_mul_le.trans
    rw [natDegree_X,add_comm]
    exact Nat.add_le_add_right (times_degree _ _ ih _) 1

theorem straight_degree (n k : ℕ) : (straight n k).natDegree ≤ 2*k := by
  rw [two_mul,straight]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    natDegree_mul_le.trans (Nat.add_le_add (half_degree _ _ x) (half_degree _ _ x))

theorem crossed_degree (n k : ℕ) : (crossed n k).natDegree ≤ 2*k := by
  rw [two_mul,crossed]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    natDegree_mul_le.trans (Nat.add_le_add (half_degree _ _ x)
      (times_degree _ _ (half_degree n k) _))

theorem degree (n k : ℕ) : (Polynomial.X * straight n k).natDegree < 2*k+2 := by
  apply Nat.lt_succ_of_le
  apply natDegree_mul_le.trans
  rw [natDegree_X,add_comm]
  exact Nat.add_le_add_right (straight_degree n k) 1

end
end Theory.KitaevCut.Hinge
