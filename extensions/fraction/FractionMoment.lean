import FractionRate

/-!
# The two-step ratio controls the gain at either parity
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem ratio_moment (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    ratio2 α n k ≤ (root α n - floorRatio α n)*gain α n (2*k) +
      root α n * floorRatio α n := by
  obtain ⟨u,hu,he⟩ := eigen ha n
  have hs := (parameter_pos ha).le
  have hf := factor_pos hs n
  have hr := root_nonneg ha n
  have hp := paths_pos hs n (2*k)
  have hl : 0 < floorRate (parameter α) n := by
    unfold floorRate baseRate
    positivity
  have hi := rayleigh hu (kernel_nonneg hs n) (kernel_symm _ _) he
  have h := total_moment (kernel_symm _ _) (kernel_floor hs) hi (by positivity) k
  rw [ratio2_raw ha,gain_raw ha,floorRatio]
  field_simp
  unfold paths
  linarith only [h]

theorem moment_bounds {x y z w p : ℝ}
    (hp : 0 < p) (hy : 0 < y) (hpy : 7*p ≤ 5*y)
    (hyx : y ≤ x) (hzx : z ≤ x) (hz2 : z^2 = y*w)
    (hu : z^2 ≤ (x-p)*y + x*p) :
    x-y ≤ 7*(x-z) ∧ x-w ≤ 2*(x-z) ∧ w-x ≤ 5*(x-z) := by
  have hx := hy.trans_le hyx
  have hp' : 7*p ≤ 5*x := hpy.trans (by linarith)
  have hl : x-y ≤ 7*(x-z) := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [hu, mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hyx),
      sq_nonneg (x-z)]
  have hw : 0 ≤ w := nonneg_of_mul_nonneg_right (hz2 ▸ sq_nonneg z) hy
  refine ⟨hl,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hx
    linarith only [hz2,sq_nonneg (x-z),mul_le_mul_of_nonneg_right hyx hw]
  apply le_of_mul_le_mul_left _ hy
  linarith only [hu,hz2, mul_le_mul_of_nonneg_left hl hp.le,
    mul_le_mul_of_nonneg_right hpy (sub_nonneg.mpr hzx)]

end
end Theory.KitaevPauli.Ring.Fraction
