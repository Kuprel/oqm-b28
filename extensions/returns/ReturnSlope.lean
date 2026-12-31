import ReturnGrowth

/-!
# How the first coefficient differences propagate

The real-valued differences below are integers. Casting simplifies the
subtractions, including those past the end of a coefficient table.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Returns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def sites (n : ℕ) : ℝ := ((n+3:ℕ):ℝ)
def allC (n k j : ℕ) : ℝ := (count n k j : ℝ)
def cost (n k j : ℕ) : ℝ := (2:ℝ)^(n+2) * ret n k j
def excess (n k j : ℕ) : ℝ :=
  (2*(k:ℝ)-j)*allC n k j - ((j:ℝ)+1)*allC n k (j+1)

theorem sites_pos (n : ℕ) : 0 < sites n := by unfold sites; positivity

theorem base_pos (n k : ℕ) : 0 < allC n k 0 := by
  unfold allC
  exact_mod_cast ordinary_pos n k

theorem cost_nonneg (n k j : ℕ) : 0 ≤ cost n k j := by unfold cost; positivity

theorem base_step (n k : ℕ) : allC n (k+1) 0 = sites n * allC n k 0 := by
  unfold allC sites
  exact_mod_cast (count_next n k).1

theorem linear_step (n k : ℕ) :
    allC n (k+1) 1 = sites n * (allC n k 1 + 2*allC n k 0) := by
  unfold allC sites
  exact_mod_cast (count_next n k).2

theorem linear (n k : ℕ) : allC n k 1 = 2*(k:ℝ)*allC n k 0 := by
  unfold allC
  exact_mod_cast first n k

theorem higher_step (n k j : ℕ) :
    allC n (k+1) (j+2) =
    sites n * (allC n k (j+2) + 2*allC n k (j+1) + allC n k j) - cost n k j := by
  rw [eq_sub_iff_add_eq]
  unfold allC cost sites
  exact_mod_cast (coefficient_balance n k j).symm

theorem excess_zero (n k : ℕ) : excess n k 0 = 0 := by
  simp [excess,linear]

theorem excess_one (n k : ℕ) :
    excess n (k+1) 1 = sites n * excess n k 1 + 2*cost n k 0 := by
  unfold excess
  rw [linear_step,higher_step n k 0,linear]
  push_cast
  ring

theorem excess_two (n k : ℕ) :
    excess n (k+1) 2 = sites n * (excess n k 2 + 2*excess n k 1) +
      3*cost n k 1 - 2*(k:ℝ)*cost n k 0 := by
  unfold excess
  rw [higher_step n k 0,higher_step n k 1,linear]
  push_cast
  ring

theorem excess_three (n k : ℕ) :
    excess n (k+1) 3 = sites n * (excess n k 3 + 2*excess n k 2 + excess n k 1) +
      4*cost n k 2 - (2*(k:ℝ)-1)*cost n k 1 := by
  unfold excess
  rw [higher_step n k 1,higher_step n k 2]
  push_cast
  ring

end
end Theory.KitaevPauli.Ring.Returns
