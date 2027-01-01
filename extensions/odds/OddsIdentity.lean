import OddsRange

/-!
# A finite identity at the inverse mark density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

def reference (x : ℝ) := 2*x/(2-x)

theorem ref_pos (hx : x ∈ target) : 0 < reference x := by
  have hi := interior hx
  exact div_pos (mul_pos two_pos hi.1) (by linarith [hi.2])

theorem ref_eq (hx : x ∈ target) : (2-x)*reference x = 2*x := by
  rw [reference,mul_div_cancel₀ _ (show 2-x ≠ 0 by linarith [(interior hx).2])]

theorem at_rate (hr : 0 < r) : reference (Zoom.rate r) = r := by
  unfold reference Zoom.rate
  have hz : 2-2*r/(2+r) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  rw [div_eq_iff hz]
  field_simp
  ring

theorem ground_size (ht : 0 < t) (h : t ≤ 1/4) (n : ℕ) :
    |signed n t| ≤ 9/4 * Turn.weight n := by
  have hh := growth_pos ht n
  rw [growth_eq] at hh
  have hw := weight_pos n
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,weight_sq]
  have hl : (2+t)^2 ≤ (9/4:ℝ)^2 := by gcongr; linarith
  linarith only [ht,hh,mul_le_mul_of_nonneg_left hl (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem identity (ht : 0 < t) (hx : x ∈ target) (he : density n t = x) :
    (2-x)*(2+t)*(Turn.weight n)^2*(t-reference x) =
    6*t+2*t*signed n t*(mode n t ⬝ᵥ (direction n *ᵥ mode n t))
      -x*((2+6*t)+(signed n t)^2) := by
  rw [density_eq,div_eq_iff (growth_pos ht n).ne',linear ht (mode_good ht n),growth_eq] at he
  rw [weight_sq]
  have hb := congrArg (fun y => ((n:ℝ)+1)*(2+t)*y) (ref_eq hx)
  linarith only [he,hb]

theorem error_estimate (ht : 0 < t) (ht' : t ≤ 1/4) (hx : x ∈ target)
    (hw : 0 < w) (hs : |s| ≤ 9/4*w) (hz : |z| ≤ w) :
    |6*t+2*t*s*z-x*((2+6*t)+s^2)| ≤ (2-x)*(2+t)*(|s| * w/4+1) := by
  have hp := (interior hx).1
  have hu := hx.2
  have h1 : |2*t*s*z| ≤ 1/2* |s| * w := by
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < 2*t by positivity)]
    gcongr
    linarith
  have h2 : 0 ≤ x*((2+6*t)+s^2) := by positivity
  have h3 : x*((2+6*t)+s^2) ≤ 4/25*((2+6*(1/4))+9/4*w* |s|) := by
    rw [← sq_abs s,pow_two]
    gcongr
  have h4 : (2-(4:ℝ)/25)*2*(|s| * w/4+1) ≤ (2-x)*(2+t)*(|s| * w/4+1) := by
    have hn : 0 < 2-x := by linarith
    have hr : (0:ℝ) < 2-4/25 := by norm_num
    gcongr
    linarith
  have h5 := abs_le.mp h1
  have h6 := mul_nonneg (abs_nonneg s) hw.le
  exact abs_le.mpr ⟨by linarith only [h3,h4,h5.1,h6,ht],
    by linarith only [h4,h5.2,h2,h6,ht']⟩

end
end Theory.KitaevCut.Odds
