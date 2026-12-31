import SurvivalBounds

/-!
# Count paths according to their number of marked moves

The recursion is in polynomials over the natural numbers. Every
coefficient is a nonnegative integer without numerical approximation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevPauli.Ring.Survival
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k : ℕ} {a b r s t c d p K x y α β : ℝ}

open Polynomial

def advance (b : Fin 2) (u v : ℕ[X]) : ℕ[X] :=
  if b = 0 then v + X*v else u + X*(u+u+v)

noncomputable def table (n : ℕ) : ℕ → Config n → ℕ[X]
  | 0, _ => 1
  | k+1, x => ∑ j : Fin (n+3), advance (x.1 j) (table n k x) (table n k (turn j x))

def polynomial (n k : ℕ) : ℕ[X] := ∑ x, table n k x
def count (n k j : ℕ) : ℕ := (polynomial n k).coeff j

theorem advance_degree {u v : ℕ[X]} (hu : u.natDegree ≤ k) (hv : v.natDegree ≤ k)
    (b : Fin 2) : (advance b u v).natDegree ≤ k+1 := by
  have ht (w : ℕ[X]) (hw : w.natDegree ≤ k) : (X*w).natDegree ≤ k+1 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  unfold advance
  split
  · exact natDegree_add_le_of_degree_le (hv.trans (Nat.le_succ k)) (ht _ hv)
  exact natDegree_add_le_of_degree_le (hu.trans (Nat.le_succ k)) (ht _
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hu hu) hv))

theorem table_degree (n k : ℕ) (x : Config n) : (table n k x).natDegree ≤ k := by
  induction k generalizing x with
  | zero => simp [table]
  | succ k ih =>
    rw [table]
    exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      advance_degree (ih x) (ih (turn j x)) (x.1 j)

theorem count_zero (n : ℕ) (h : k < j) : count n k j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_sum_le_of_forall_le _ _
    (fun x _ => table_degree n k x)).trans_lt h)

def value (s : ℝ) (p : ℕ[X]) : ℝ := eval s (p.map (Nat.castRingHom ℝ))

theorem advance_value (b : Fin 2) (u v : ℕ[X]) (s : ℝ) :
    value s (advance b u v) = idle s b * value s u + jump s b * value s v := by
  unfold value advance idle jump
  split <;> simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,eval_add,
    eval_mul,eval_X] <;> ring

theorem value_sum {ι : Type} [Fintype ι] (s : ℝ) (f : ι → ℕ[X]) :
    value s (∑ i, f i) = ∑ i, value s (f i) := by
  rw [value,Polynomial.map_sum,eval_finsetSum]
  rfl

theorem table_value (s : ℝ) (n k : ℕ) (x : Config n) :
    value s (table n k x) = ((kernel s n)^k *ᵥ fun _ => 1) x := by
  induction k generalizing x with
  | zero => simp [table,value]
  | succ k ih =>
    rw [table,value_sum,pow_succ',← mulVec_mulVec,kernel_row]
    exact Finset.sum_congr rfl fun j _ => by rw [advance_value,ih,ih]

theorem polynomial_value (s : ℝ) (n k : ℕ) :
    value s (polynomial n k) = paths s n k := by
  rw [polynomial,value_sum]
  simp only [table_value,mulVec,dotProduct,mul_one,paths,total]

end
end Theory.KitaevPauli.Ring.Survival
