import CoverLeft

/-!
# Linear lengths give zero observed separation and two incorrect endpoints
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

/-- The necessary length eventually exceeds every prescribed linear scale. -/
theorem superlinear (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a*(n:ℝ) < minimumLength n := by
  let b := |a| + 1
  have hb : 0 < b := by unfold b;positivity
  have ha : a < b := by unfold b;linarith only [le_abs_self a]
  obtain ⟨m,hm⟩ := exists_nat_gt (85/6 * Real.exp (8*b))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2] with n hn hn'
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn'
  have h₁ : Real.exp (8*b) < 6*(n:ℝ)/85 := by linarith only [hm,show (m:ℝ) ≤ n by exact_mod_cast hn]
  have hg : 8*b ≤ Real.log (6*(n:ℝ)/85) := le_of_lt
    ((Real.lt_log_iff_exp_lt (by have := h₂;positivity)).mpr h₁)
  unfold minimumLength
  have h₃ : 0 ≤ ((n:ℝ)-1)/4 := by linarith
  have h₄ := mul_le_mul_of_nonneg_left hg h₃
  have h₅ := mul_le_mul_of_nonneg_right h₂ hb.le
  have h₆ := mul_lt_mul_of_pos_right ha (show (0:ℝ) < n by linarith)
  linarith only [h₄,h₅,h₆]

theorem low_diverges (N K : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hK : ∀ᶠ j in atTop, 0 < K j ∧ (low (N j) (K j)).Nonempty) :
    Tendsto (fun j => (K j:ℝ)/N j) atTop atTop := by
  rw [tendsto_atTop]
  intro a
  filter_upwards [hN.eventually (superlinear a),hN.eventually (eventually_gt_atTop 1),hK]
    with j hj hn hk
  obtain ⟨h,g⟩ := hk
  obtain ⟨i,hi⟩ := g
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < N j by omega))]
  exact (hj.trans (length_needed hn h hi)).le

theorem diagonal (N K : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hK : Tendsto K atTop atTop) (hs : ∀ᶠ j in atTop, (K j:ℝ) ≤ minimumLength (N j)) :
    (∀ᶠ j in atTop, Odds.amplitude (N j,K j) = 0 ∧ (2-late (N j,K j))/4 = 1/2) ∧
    Tendsto (fun j => (2-early (N j,K j))/4) atTop (𝓝 (191/400)) := by
  have he := hN.eventually (eventually_gt_atTop 1)
  have hg := hK.eventually (eventually_ge_atTop 15)
  constructor
  · filter_upwards [he,hg,hs] with j hn hk hj
    exact (wrong_limit hn (by omega) hj).symm
  · have h := ((start_limit.comp hK).const_sub 2).div_const 4
    rw [show (2-9/100)/4=(191/400:ℝ) by norm_num] at h
    apply h.congr'
    filter_upwards [he,hg,hs] with j hn hk hj
    simp only [early,Function.comp_apply,left_index hn hk hj]

theorem bounded_length (N K : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hK : Tendsto K atTop atTop) (hs : ∀ᶠ j in atTop, (K j:ℝ) ≤ a*N j) :
    (∀ᶠ j in atTop, Odds.amplitude (N j,K j) = 0 ∧ (2-late (N j,K j))/4 = 1/2) ∧
    Tendsto (fun j => (2-early (N j,K j))/4) atTop (𝓝 (191/400)) := by
  apply diagonal N K hN hK
  filter_upwards [hN.eventually (superlinear a),hs] with j hj hj'
  exact hj'.trans hj.le

end
end Theory.KitaevCut.Cover
