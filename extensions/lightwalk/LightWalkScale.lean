import LightWalkWeight

/-! The change of normalization dominates the new marked edges. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

def stay (s : ℝ) := scale s / (1+s)^2

theorem stay_pos (hs : 0 ≤ s) : 0 < stay s := div_pos (scale_pos hs) (by positivity)
theorem stay_le (hs : 0 ≤ s) : stay s ≤ 1 := by
  rw [stay,div_le_iff₀ (by positivity),scale]
  nlinarith only [sq_nonneg s]

theorem stay_gap (ht : 0 ≤ t) (hs : 0 ≤ s) :
    stay t - stay s = (s-t)*(s+t+2*s*t)/((1+t)^2*(1+s)^2) := by
  unfold stay scale
  field_simp
  ring

theorem stay_lt (ht : 0 ≤ t) (hst : t < s) : stay s < stay t := by
  have hs := ht.trans_lt hst
  have hd := sub_pos.mpr hst
  rw [← sub_pos,stay_gap ht hs.le]
  positivity

theorem product_lower (ht : 0 ≤ t) (hst : t < s) :
    2*s^2*(1+t)^2 ≤ (s+t+2*s*t)*(2*s-t+2*s*t) := by
  have hu : 0 ≤ 2*s^2*t+2*s^2*t^2+t*(s-t) :=
    add_nonneg (by positivity) (mul_nonneg ht (sub_nonneg.mpr hst.le))
  linarith only [hu]

theorem scaled_gain (ht : 0 ≤ t) (hst : t < s) (hr : 0 < r) :
    stay s * (1+part s t*(4*field s*r)) ≤ stay s + (4*r/s)*(stay t - stay s) := by
  have hs := ht.trans_lt hst
  rw [mul_add,mul_one,stay_gap ht hs.le]
  refine add_le_add le_rfl ?_
  have hd := part_denom ht hst
  unfold stay scale part field
  unfold scale
  have hh := sub_pos.mpr hst
  field_simp
  linarith only [product_lower ht hst]

theorem scaled_strict (ht : 0 ≤ t) (hst : t < s) (hr' : 4*r < s) :
    stay s + (4*r/s)*(stay t - stay s) < stay t := by
  have hs := ht.trans_lt hst
  have he : 4*r/s < 1 := (div_lt_one hs).mpr hr'
  linarith only [mul_lt_mul_of_pos_right he (sub_pos.mpr (stay_lt ht hst))]

end
end Theory.KitaevPauli.Ring.LightWalk
