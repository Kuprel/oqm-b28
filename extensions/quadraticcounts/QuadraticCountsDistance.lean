import QuadraticCountsMode

/-! Sum the distance to the mode by telescoping the two sides separately. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.QuadraticCounts
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open TiltedReturns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

def distTerm (l i j : ℕ) := |(j:ℝ)-i| * term l i j

theorem left_cost (hi : i < l) :
    (∑ j ∈ Finset.range i, distTerm l i j) ≤ flow l i i := by
  have hz : flow l i 0 = 0 := by simp [flow]
  rw [← sub_zero (flow l i i),← hz,← Finset.sum_range_sub]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j < i := Finset.mem_range.mp hj
  have hh : (j:ℝ) ≤ i := by exact_mod_cast hj'.le
  have he := flow_eq hi (hj'.trans hi).le
  rw [distTerm,abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith only [he,mul_nonneg (mul_nonneg (odds_pos hi) (sub_nonneg.mpr hh)) (term_nn hi j)]

theorem right_cost (hi : i < l) :
    (∑ j ∈ Finset.Ico i (l+1), distTerm l i j) ≤ flow l i i := by
  have hz : flow l i (l+1) = 0 := by simp [flow,term]
  have hh : (∑ j ∈ Finset.Ico i (l+1), (flow l i j - flow l i (j+1))) = flow l i i := by
    rw [Finset.sum_Ico_eq_sub _ (by omega),Finset.sum_range_sub',Finset.sum_range_sub',hz]
    ring
  refine le_trans ?_ hh.le
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hj
  have he := flow_eq hi (Nat.le_of_lt_succ h2)
  have h0 : (i:ℝ) ≤ j := by exact_mod_cast h1
  rw [distTerm,abs_of_nonneg (sub_nonneg.mpr h0)]
  linarith only [he,mul_nonneg (mul_nonneg (odds_pos hi) (sub_nonneg.mpr h0)) (term_nn hi j)]

theorem distance (hi : i < l) :
    (∑ j ∈ Finset.range (l+1), distTerm l i j) ≤ 2*(i:ℝ)*term l i i := by
  rw [← Finset.sum_range_add_sum_Ico _ (show i ≤ l+1 by omega)]
  have h := add_le_add (left_cost hi) (right_cost hi)
  rw [flow] at h
  linarith only [h]

end
end Theory.KitaevPauli.Ring.QuadraticCounts
