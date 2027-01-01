import InitialRangeStay
import InitialRangeLoss

/-!
# A strict margin in all columns satisfying the ratio condition
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InitialRange
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward WalkGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem retained (hs : 0 ≤ s) (hj : j ≤ 2*k)
    (small : (j:ℝ) ≤ s * (((2*k:ℕ):ℝ)-j))
    (hb : 1998 * s * sites n ≤ 1) (hl : l < n+3) :
    998/999 * coeff (2*k) j ≤ coeff (age k l) j := by
  have h1 : (2*k:ℕ) ≤ age k l + 2*(n+3) := by unfold age; omega
  have h2 : ((2*k:ℕ):ℝ) ≤ (age k l:ℝ) + 2 * sites n := by unfold sites; exact_mod_cast h1
  apply le_trans _ (coeff_keep hs hj small (show age k l ≤ 2*k by unfold age; omega))
  apply mul_le_mul_of_nonneg_right _ (coeff_nonneg _ _)
  linarith only [hb,mul_le_mul_of_nonneg_right h2 hs]

theorem total_gain (hs : 0 ≤ s) (hj : j ≤ 2*k)
    (small : (j:ℝ) ≤ s * (((2*k:ℕ):ℝ)-j))
    (hb : 1998 * s * sites n ≤ 1) (hmin : n+3 ≤ k) :
    998/999 * coeff (2*k) j * sites n ≤
      ∑ l ∈ Finset.range k, 2*coeff (age k l) j * D n l 0 := by
  have hc := coeff_nonneg (2*k) j
  refine (mul_le_mul_of_nonneg_left (mass_first n) (by positivity :
    0 ≤ 998/999 * coeff (2*k) j)).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ l ∈ Finset.range (n+3), 2*coeff (age k l) j * D n l 0 := by
      refine Finset.sum_le_sum fun l hl => ?_
      linarith only [mul_le_mul_of_nonneg_right
        (retained hs hj small hb (Finset.mem_range.mp hl)) (D_nonneg n l 0)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmin)
      fun l _ _ => mul_nonneg (mul_nonneg (by norm_num) (coeff_nonneg _ _)) (D_nonneg n l 0)

theorem net (hn : 512 < n+3) (hs : 0 ≤ s) (hj : j ≤ 2*k)
    (small : (j:ℝ) ≤ s * (((2*k:ℕ):ℝ)-j))
    (hb : 1998 * s * sites n ≤ 1) (hmin : n+3 ≤ k) (hmax : k ≤ 100*(n+3)^2) :
    coeff (2*k) j * sites n / 333 ≤ R n k (j+1) := by
  have hc := coeff_nonneg (2*k) j
  have hp := sites_pos n
  have he := mul_le_mul_of_nonneg_left (moment_bound hn hs hb hmax)
    (by positivity : 0 ≤ 2 * coeff (2*k) j * s)
  have hf := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ coeff (2*k) j * sites n)
  linarith only [he,hf,total_gain hs hj small hb hmin,total_loss hs hj small n]

end
end Theory.KitaevPauli.Ring.InitialRange
