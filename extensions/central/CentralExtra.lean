import PathGapEnergy

/-!
# Ordinary moves, their marked copies, and extra moves
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

/-- At an empty site there are two moves with no ordinary counterpart,
a flip and one of the two marked stays. Count only those as extra. -/
def extraMove (b : Fin 2) (u v : ℕ[X]) : ℕ[X] :=
  if b = 0 then v else u + X*(u+v)

noncomputable def extraTable (n : ℕ) : ℕ → Config n → ℕ[X]
  | 0, _ => 1
  | k+1, x => ∑ j : Fin (n+3), extraMove (x.1 j) (extraTable n k x)
      (extraTable n k (turn j x))

def extraPoly (n k : ℕ) := ∑ x, extraTable n k x
def extra (n k i : ℕ) := (extraPoly n k).coeff i

theorem extra_degree (n k : ℕ) (x : Config n) : (extraTable n k x).natDegree ≤ k := by
  induction k generalizing x with
  | zero => simp [extraTable]
  | succ k ih =>
    rw [extraTable]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    rw [extraMove]
    split
    · exact (ih _).trans (Nat.le_succ k)
    exact natDegree_add_le_of_degree_le ((ih x).trans (Nat.le_succ k))
      (natDegree_mul_le.trans (by rw [natDegree_X]
                                  have h := natDegree_add_le_of_degree_le (ih x) (ih (turn j x))
                                  omega))

theorem extra_length (n k : ℕ) :
    ((extraPoly n k).map (Nat.castRingHom ℝ)).natDegree < k+1 := by
  apply Nat.lt_succ_of_le
  exact natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun x _ => extra_degree n k x)

theorem expand_table (hs : 0 ≤ s) (n k : ℕ) (x : Config n) :
    value s (table n k x) = (1+s)^k * value (s/(1+s)) (extraTable n k x) := by
  induction k generalizing x with
  | zero => simp [table,extraTable,value]
  | succ k ih =>
    rw [table,extraTable,value_sum,value_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [advance_value,ih x,ih (turn j x),extraMove,idle,jump]
    split
    · ring
    simp only [value,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,eval_add,
      eval_mul,eval_X]
    field_simp
    ring

theorem expand_value (hs : 0 ≤ s) (n k : ℕ) :
    value s (polynomial n k) = (1+s)^k * value (s/(1+s)) (extraPoly n k) := by
  rw [polynomial,extraPoly,value_sum,value_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => expand_table hs _ _ _

theorem extra_value (n k : ℕ) (x : ℝ) :
    value x (extraPoly n k) = ∑ i ∈ Finset.range (k+1), (extra n k i : ℝ) * x^i := by
  rw [value,Polynomial.eval_eq_sum_range' (extra_length n k)]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * x^i)
    (coeff_map (Nat.castRingHom ℝ) i)

end
end Theory.KitaevPauli.Ring.Central
