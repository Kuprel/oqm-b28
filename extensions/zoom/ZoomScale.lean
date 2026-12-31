import ZoomSlope

/-!
# The two tilted estimates hold uniformly for signed values of absolute value at most one
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Real

def edge (a h t : ℝ) := exp (-a*h) * (1+(t*exp h-1)^2)

theorem scalar (n : ℕ) (t : ℝ) :
    level n t = (n:ℝ)*(2+t)^2 + (t-1)^2 := by unfold level;ring

theorem growth (hn : 0 < (n:ℝ)) (hs : s^2 ≤ 1)
    (he : profile a t h + edge a h t * (n:ℝ)⁻¹ < (2+t)^2) :
    GoodTilt n a h t s := by
  obtain hg := mul_lt_mul_of_pos_right he hn
  rw [add_mul,mul_assoc,inv_mul_cancel₀ hn.ne',mul_one] at hg
  unfold GoodTilt radius
  rw [scalar,scalar]
  unfold profile edge at hg
  linarith only [hg,hs,sq_nonneg (t-1)]

theorem large {w : ℕ → ℕ} {z₀ : ℕ → ℝ} (hw : Tendsto w atTop atTop)
    (hz : Tendsto z₀ atTop (𝓝 r)) (hg : profile a r h < (2+r)^2) :
    ∀ᶠ j in atTop, ∀ s : ℝ, s^2 ≤ 1 → GoodTilt (w j) a h (z₀ j) s := by
  have h₁ : Continuous (fun t => profile a t h) := by unfold profile;fun_prop
  have h₂ : Continuous (edge a h) := by unfold edge;fun_prop
  have h₃ : Continuous (fun t : ℝ => (2+t)^2) := by fun_prop
  have hm : Tendsto (fun j => (w j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hw
  have he := ((h₁.tendsto _).comp hz).add
    (((h₂.tendsto _).comp hz).mul hm.inv_tendsto_atTop)
  simp only [mul_zero,add_zero] at he
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    he.eventually_lt ((h₃.tendsto r).comp hz) hg] with j hj hl s hs
  exact growth hj hs hl

end
end Theory.KitaevCut.Zoom
