import EndpointPair

/-!
# Support and evaluation of the two path tables
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Endpoint
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

theorem advance_pos {u v : ℕ[X]} (hu : ∀ i ≤ k, 0 < u.coeff i)
    (hv : ∀ i ≤ k, 0 < v.coeff i) (b : Fin 2) (hj : j ≤ k+1) :
    0 < (advance b u v).coeff j := by
  cases j with
  | zero =>
    unfold advance
    split <;> simp only [coeff_add,coeff_X_mul_zero,add_zero]
    · exact hv _ (by omega)
    · exact hu _ (by omega)
  | succ j =>
    have h := hv j (by omega)
    unfold advance
    split <;> simp only [coeff_add,coeff_X_mul] <;> omega

theorem table_pos (n k : ℕ) (w : Config n) : ∀ i ≤ k, 0 < (table n k w).coeff i := by
  induction k generalizing w with
  | zero =>
    intro i h
    rw [show i=0 by omega]
    simp [table]
  | succ k ih =>
    intro i hi
    rw [table,finsetSum_coeff]
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨0,Finset.mem_univ _,advance_pos (ih w) (ih (turn 0 w)) _ hi⟩

theorem count_pos (n : ℕ) (h : j ≤ k) : 0 < count n k j := by
  rw [count,polynomial,finsetSum_coeff]
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨point 0,Finset.mem_univ _,table_pos n k _ _ h⟩

theorem value_at {p : ℕ[X]} (h : p.natDegree ≤ k) (s : ℝ) :
    value s p = ∑ j ∈ Finset.range (k+1), (p.coeff j:ℝ)*s^j := by
  have hn : (p.map (Nat.castRingHom ℝ)).natDegree < k+1 :=
    Nat.lt_succ_of_le (natDegree_map_le.trans h)
  rw [value,eval_eq_sum_range' hn]
  simp only [coeff_map]
  rfl

theorem total_formula (s : ℝ) (n k : ℕ) :
    paths s n k = ∑ i ∈ Finset.range (k+1), allC n k i*s^i := by
  rw [← polynomial_value]
  exact value_at (natDegree_sum_le_of_forall_le _ _ (fun w _ => table_degree n k w)) s

def oneC (n k j : ℕ) : ℝ := (ret n k j:ℝ)

theorem back_formula (s : ℝ) (n k : ℕ) :
    back s n k = ∑ i ∈ Finset.range (k+1), oneC n k i*s^i := by
  rw [← returns_value]
  exact value_at (natDegree_sum_le_of_forall_le _ _ (fun i _ => visits_degree n k (point i))) s

theorem all_pos (n : ℕ) (h : j ≤ k) : 0 < allC n k j := by
  unfold allC
  exact_mod_cast count_pos n h

theorem one_nonneg (n k j : ℕ) : 0 ≤ oneC n k j := Nat.cast_nonneg _

theorem paths_pos (hs : 0 ≤ s) (n k : ℕ) : 0 < paths s n k := by
  rw [total_formula]
  apply Finset.sum_pos' (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs i))
  exact ⟨0,Finset.mem_range.mpr (by omega),by rw [pow_zero,mul_one];exact base_pos n k⟩

theorem back_nonneg (hs : 0 ≤ s) (n k : ℕ) : 0 ≤ back s n k := by
  rw [back_formula]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (one_nonneg n k i) (pow_nonneg hs i)

end
end Theory.KitaevPauli.Ring.Endpoint
