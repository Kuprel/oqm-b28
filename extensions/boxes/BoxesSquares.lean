import BoxesMerge

/-!
# Pairing a marked half with its time reversal
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Boxes
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Polynomial Finset

theorem pair_lower (k j : ℕ) (u : Config n) :
    ∑ i ∈ range (j+1), cell (ways n k u) i (j-i)^2 ≤
    cell (ways n k u * other n k u) j j := by
  rw [cell,coeff_mul,finsetSum_coeff]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l =>
    ((ways n k u).coeff i * (other n k u).coeff l).coeff j)]
  apply sum_le_sum
  intro i hi
  have h : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_mul]
  refine le_trans ?_ (single_le_sum (f := fun v : ℕ × ℕ =>
    ((ways n k u).coeff i).coeff v.1 * ((other n k u).coeff (j-i)).coeff v.2)
    (fun _ _ => Nat.zero_le _)
    (show (j-i,i) ∈ HasAntidiagonal.antidiagonal j from
      HasAntidiagonal.mem_antidiagonal.mpr (Nat.sub_add_cancel h)))
  change _ ≤ cell (ways n k u) i (j-i) * cell (other n k u) (j-i) i
  rw [← ways_flip k u i (j-i),sq]

theorem count_sum (n k j : ℕ) (hj : j ≤ k) :
    Survival.count n k j = ∑ u, ∑ i ∈ range (j+1), cell (ways n k u) i (j-i) := by
  rw [split_count,sum_comm (s := univ) (t := range (j+1))]
  refine (sum_subset (range_mono (Nat.succ_le_succ hj)) ?_).symm.trans ?_
  · intro i _ hi
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [ite_eq_right hi]
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),entry,color,cell_sum]
  rfl

theorem avg {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f

theorem square_le (n k j : ℕ) (hj : j ≤ k) :
    Survival.count n k j ^ 2 ≤ 2^(n+2) * (j+1) * entry n (2*k) j j := by
  rw [count_sum n k j hj,entry,split_colors,cell_sum]
  refine (avg _ _).trans ?_
  rw [card_univ,states,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro u _
  refine (avg _ _).trans ?_
  rw [card_range]
  exact Nat.mul_le_mul_left _ (pair_lower k j u)

end
end Theory.KitaevPauli.Ring.Boxes
