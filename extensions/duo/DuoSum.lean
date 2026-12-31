import DuoReverse
import DuoStrict

/-!
# The weighted two-dimensional distribution
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Polynomial

theorem color_left (n k : ℕ) : (color n k).natDegree ≤ k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  ext j
  rw [coeff_zero]
  exact cutoff_x n k j hi

theorem color_right (n k i : ℕ) : ((color n k).coeff i).natDegree ≤ k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ h => cutoff_y n k i h

def weight (n k i j : ℕ) (x y : ℝ) : ℝ := (entry n k i j : ℝ) * y^j * x^i

def average (n k : ℕ) (f : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), f i j * weight n k i j x y

theorem free_sum (x y : ℝ) (n k : ℕ) :
    sumFree x y n k =
      ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), weight n k i j x y := by
  rw [← color_plug]
  change eval₂ (atOne y) x (color n k) = _
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (color_left n k))]
  apply Finset.sum_congr rfl
  intro i _
  change eval₂ (Nat.castRingHom ℝ) y ((color n k).coeff i) * x^i = _
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (color_right n k i)),Finset.sum_mul]
  rfl

theorem free_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (n k : ℕ) : 0 < sumFree x y n k := by
  have h (i j : ℕ) : 0 ≤ weight n k i j x y := by unfold weight; positivity
  have he : 0 ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
  rw [free_sum]
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (f := fun i => ∑ j ∈ Finset.range (k+1), weight n k i j x y)
    (fun i _ => Finset.sum_nonneg fun j _ => h i j) he)
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _ => h 0 j) he)
  rw [weight,first_row,bin2,Nat.choose_zero_right]
  positivity

theorem front_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hi : i ≤ k) (hj : j ≤ k) (n : ℕ) :
    weight n k i j x y ≤ sumFree x y n k := by
  rw [free_sum]
  have h (u v : ℕ) : 0 ≤ weight n k u v x y := by unfold weight; positivity
  apply le_trans _ (Finset.single_le_sum
    (f := fun i => ∑ j ∈ Finset.range (k+1), weight n k i j x y)
    (fun i _ => Finset.sum_nonneg fun j _ => h i j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  exact Finset.single_le_sum (fun j _ => h i j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

end
end Theory.KitaevPauli.Ring.Duo
