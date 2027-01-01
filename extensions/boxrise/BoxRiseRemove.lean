import BoxRiseStep

/-!
# Removing a forward mark at polynomial cost
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.BoxRise
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter Boxes PathGap
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Polynomial

theorem scaled (N i j : ℕ) (f : Two) :
    cell ((N:Two)*f) i j = N*cell f i j := by
  rw [cell,cell,coeff_natCast_mul,coeff_natCast_mul,Nat.cast_id]

theorem extra_bound (n k i j : ℕ) : cell (extra n k) i j ≤ 2*(n+3)*entry n k i j := by
  rw [extra,entry,show color n k = ∑ u : Config n, ways n k u from rfl,
    cell_sum,cell_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [scaled]
  exact Nat.mul_le_mul_right _ (choices_le u)

def base (n k : ℕ) : Two := ((n+3:ℕ):Two) * ((1+C X)*color n k)

theorem base_lower (n k i j : ℕ) : cell (base n k) i j ≤ entry n (k+1) i j := by
  rw [entry,extend,mul_assoc,add_cell,base]
  exact Nat.le_add_right _ _

theorem plus (n k i j : ℕ) :
    entry n (k+1) (i+1) j = cell (base n k) (i+1) j + cell (extra n k) i j := by
  rw [entry,extend,mul_assoc,add_cell,cell_x,base]

theorem base_eq (n k i j : ℕ) : cell (base n k) i j =
    (n+3)*(entry n k i j + cell (C X*color n k) i j) := by
  rw [base,scaled,add_mul (1:Two),one_mul,add_cell]
  rfl

theorem remove (n k i j : ℕ) : entry n k (i+1) j ≤ 2*k*entry n k i j := by
  induction k generalizing j with
  | zero => rw [outside n (by omega : 0 < i+1+j)]; exact Nat.zero_le _
  | succ k ih =>
    have h : cell (base n k) (i+1) j ≤ 2*k*cell (base n k) i j := by
      rw [base_eq,base_eq,mul_left_comm (2*k),mul_add (2*k)]
      refine Nat.mul_le_mul_left _ (Nat.add_le_add (ih j) ?_)
      cases j with
      | zero => simp only [cell,coeff_C_mul,coeff_X_mul_zero,mul_zero,le_refl]
      | succ j =>
        rw [cell_y,cell_y]
        exact ih j
    have he : cell (extra n k) i j ≤ 2*cell (base n k) i j := by
      rw [base_eq]
      exact (extra_bound n k i j).trans (by rw [mul_assoc]; gcongr; omega)
    rw [plus]
    refine (Nat.add_le_add h he).trans ?_
    rw [← add_mul,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (base_lower n k i j)

theorem both (n k i : ℕ) :
    entry n k (i+1) (i+1) ≤ (2*k)^2*entry n k i i := by
  rw [sq,mul_assoc]
  refine (remove n k i _).trans (Nat.mul_le_mul_left _ ?_)
  rw [swap n k i (i+1)]
  exact remove n k i i

end
end Theory.KitaevPauli.Ring.BoxRise
