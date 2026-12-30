import FallPair

/-!
# Negative response on an interval at all large lengths

Two applications of the Rayleigh principle suffice. No derivatives or
uniform convergence of the energies are required.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Descent
open Splice _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

theorem response_sq {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1) (t : ℝ) :
    response t u ^ 2 ≤ 4 * cost t u := by
  have h : 0 ≤ cost (t-response t u/2) u :=
    div_nonneg (dot_self_nonneg _) (by positivity)
  rw [supporting hu _ t] at h
  linarith only [h]

theorem at_right (ha : 0 < a) (hab : a < b) (hw : b-a ≤ k)
    (hd : 7*k*(b-a) ≤ level a n - level b n)
    {u : Cube n → ℝ} (hu : Good (arm b n) u s) :
    response b u ≤ -6*k := by
  have h := ground_change ha (ha.trans hab) hu
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hab)
  linarith only [h,hd,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hab.le)]

theorem negative_trial (ha : 0 < a) (hab : a < b) (hw : b-a ≤ k)
    (hd : 7*k*(b-a) ≤ level a n - level b n)
    (hz : z ∈ Icc b (b+k)) {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1)
    (hc : cost z u ≤ level z n + k*(b-a)) :
    response z u ≤ -2*k := by
  have hb := ha.trans hab
  obtain ⟨v,s,hv⟩ := exists_arm hb n
  have hrs := at_right ha hab hw hd hv
  have h₁ := ground_change (hb.trans_le hz.1) hb hv
  have h₂ := trial_change ha hu z
  have hs := mul_le_mul_of_nonneg_right hrs (sub_nonneg.mpr hz.1)
  have h₃ := mul_le_mul_of_nonneg_right (show z-b ≤ k by linarith [hz.2])
    (sub_nonneg.mpr hz.1)
  have h₄ := mul_le_mul_of_nonneg_right (show z-a ≤ 2*k by linarith [hz.2])
    (sub_nonneg.mpr (hab.le.trans hz.1))
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (hab.trans_le hz.1))
  linarith only [h₁,h₂,hs,h₃,h₄,hc,hd,
    mul_nonneg ((sub_pos.mpr hab).le.trans hw) (sub_nonneg.mpr hab.le),
    mul_nonneg ((sub_pos.mpr hab).le.trans hw) (sub_nonneg.mpr hz.1)]

theorem persistent_drop (ha : 0 < a) (hab : a < b) (hk : 0 < k)
    (hd : 8*k*(b-a) ≤ limit a - limit b) :
    ∀ᶠ n in atTop, 7*k*(b-a) ≤ level a n - level b n := by
  have hh : 7*k*(b-a) < limit a - limit b := by
    linarith only [hd,mul_pos hk (sub_pos.mpr hab)]
  filter_upwards [((level_limit ha).sub (level_limit (ha.trans hab))).eventually
    (lt_mem_nhds hh)] with j hj using le_of_lt hj

theorem right_pos (ha : 0 < a) (hab : a < b) (hk : 0 < k) (hw : b-a ≤ k)
    (hd : 8*k*(b-a) ≤ limit a - limit b) : 0 < limit b := by
  have hb := ha.trans hab
  apply lt_of_lt_of_le (show 0 < 9*k^2 by positivity)
  apply ge_of_tendsto (level_limit hb)
  filter_upwards [persistent_drop ha hab hk hd] with j hj
  obtain ⟨v,s,hv⟩ := exists_arm hb j
  have h := response_sq hv.unit b
  rw [realized hb hv] at h
  have hs := at_right ha hab hw hj hv
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hk.le,sq_nonneg (response b v+6*k)]

end
end Theory.KitaevCut.Descent
