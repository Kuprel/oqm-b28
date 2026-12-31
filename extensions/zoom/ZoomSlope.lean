import ZoomLong

/-!
# The limiting fraction of marks that selects the two tilts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Real

def rate (r : ℝ) := 2*r/(2+r)
def profile (a r h : ℝ) := exp (-a*h) * (2+r*exp h)^2

theorem profile_zero (a r : ℝ) : profile a r 0 = (2+r)^2 := by simp [profile]

theorem tangency (hr : 0 < r) (a : ℝ) :
    HasDerivAt (profile a r) ((rate r - a) * (2+r)^2) 0 := by
  have e := hasDerivAt_id' (0:ℝ)
  have g := ((e.const_mul (-a)).exp).mul (((e.exp.const_mul r).const_add 2).pow 2)
  convert g using 1
  · rfl
  simp [rate]
  field_simp
  ring

theorem left (hr : 0 < r) (ha : a < rate r) :
    ∃ h < (0:ℝ), profile a r h < (2+r)^2 := by
  have he := (hasDerivAt_iff_tendsto_slope.mp (tangency hr a)).mono_left
    (nhdsLT_le_nhdsNE 0)
  have hp := mul_pos (sub_pos.mpr ha) (show 0 < (2+r)^2 by positivity)
  obtain ⟨h,hh,hs⟩ := ((he.eventually (Ioi_mem_nhds hp)).and
    (self_mem_nhdsWithin : ∀ᶠ h in 𝓝[<] (0:ℝ), h ∈ Set.Iio (0:ℝ))).exists
  change 0 < slope (profile a r) 0 h at hh
  rw [slope_def_field,profile_zero,sub_zero,lt_div_iff_of_neg hs,zero_mul] at hh
  exact ⟨h,hs,sub_neg.mp hh⟩

theorem right (hr : 0 < r) (hb : rate r < b) :
    ∃ h > (0:ℝ), profile b r h < (2+r)^2 := by
  have he := (hasDerivAt_iff_tendsto_slope.mp (tangency hr b)).mono_left
    (nhdsGT_le_nhdsNE 0)
  have hp := mul_neg_of_neg_of_pos (sub_neg.mpr hb) (show 0 < (2+r)^2 by positivity)
  obtain ⟨h,hh,hs⟩ := ((he.eventually (Iio_mem_nhds hp)).and
    (self_mem_nhdsWithin : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Set.Ioi (0:ℝ))).exists
  change slope (profile b r) 0 h < 0 at hh
  rw [slope_def_field,profile_zero,sub_zero,div_lt_iff₀ hs,zero_mul] at hh
  exact ⟨h,hs,sub_neg.mp hh⟩

end
end Theory.KitaevCut.Zoom
