import InitialRangeSource
import InitialRangeRatio

/-!
# All negative contributions are paid for by one weighted return moment
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InitialRange
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward WalkGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem drop_positive (n l i : ℕ) :
    -(2*((l:ℝ)+1)*D n l i) ≤ source n l (i+1) := by
  rw [source]
  linarith only [D_nonneg n l i,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (D_nonneg n l i),
    mul_nonneg (show 0 ≤ (i:ℝ)+3 by positivity) (D_nonneg n l (i+1))]

theorem past_D (n : ℕ) (h : l < i) : D n l i = 0 := by
  rw [D_ratio,ret_end n h,Nat.cast_zero,zero_div]

theorem partial_value (hs : 0 ≤ s) (n l j : ℕ) :
    ∑ i ∈ Finset.range j, D n l i * s^i ≤ evaluated s n l := by
  unfold evaluated
  rcases le_total j (l+1) with h|h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      fun i _ _ => mul_nonneg (D_nonneg n l i) (pow_nonneg hs i)
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hz : ∑ i ∈ Finset.Ico (l+1) j, D n l i * s^i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := (Finset.mem_Ico.mp hi).1
    rw [past_D n (by omega),zero_mul]
  rw [hz,add_zero]

theorem term_loss (hs : 0 ≤ s) (hj : j ≤ 2*k)
    (small : (j:ℝ) ≤ s * (((2*k:ℕ):ℝ)-j)) (n l : ℕ) (hi : i < j) :
    -(2 * coeff (2*k) j * s * ((l:ℝ)+1) * (D n l i * s^i)) ≤
      coeff (age k l) (j-(i+1)) * source n l (i+1) := by
  have h1 := (coeff_inc (show age k l ≤ 2*k by unfold age; omega) (j-(i+1))).trans
    (ratio_all hs hj small hi)
  rw [pow_succ] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (D_nonneg n l i)
  have h3 := mul_le_mul_of_nonneg_left (drop_positive n l i)
    (coeff_nonneg (age k l) (j-(i+1)))
  linarith only [h3,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (l:ℝ)+1)]

theorem spread_lower (hs : 0 ≤ s) (hj : j ≤ 2*k)
    (small : (j:ℝ) ≤ s * (((2*k:ℕ):ℝ)-j)) (n l : ℕ) :
    2*coeff (age k l) j * D n l 0 -
      2*coeff (2*k) j * s * (((l:ℝ)+1)*evaluated s n l) ≤
    spread (source n l) (age k l) j := by
  rw [spread,Finset.sum_range_succ',source,Nat.sub_zero]
  have h := Finset.sum_le_sum (s := Finset.range j)
    (fun i hi => term_loss hs hj small n l (Finset.mem_range.mp hi))
  rw [Finset.sum_neg_distrib,← Finset.mul_sum] at h
  have hc := coeff_nonneg (2*k) j
  linarith only [h,mul_le_mul_of_nonneg_left (partial_value hs n l j)
    (by positivity : 0 ≤ 2*coeff (2*k) j*s*((l:ℝ)+1))]

theorem total_loss (hs : 0 ≤ s) (hj : j ≤ 2*k)
    (small : (j:ℝ) ≤ s * (((2*k:ℕ):ℝ)-j)) (n : ℕ) :
    (∑ l ∈ Finset.range k, 2*coeff (age k l) j * D n l 0) -
      2*coeff (2*k) j * s * (∑ l ∈ Finset.range k, ((l:ℝ)+1)*evaluated s n l) ≤
    R n k (j+1) := by
  rw [as_history,history,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun l _ => spread_lower hs hj small n l

end
end Theory.KitaevPauli.Ring.InitialRange
