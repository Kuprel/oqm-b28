import BandLimit

/-!
# Eventual failure for every rounding of the mark fraction
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Band
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory
variable {x y w d g M θ : ℝ} {l : ℕ}

variable {I : ℕ → ℕ}

theorem floor_close (hn : 0 < n) (ht : 0 < t) (k : ℕ) :
    ∃ i, |offset n t k i| < 1 := by
  let x := 2*(k:ℝ)*density n t
  have h : 0 ≤ x := mul_nonneg (by positivity) (density_pos hn ht).le
  refine ⟨⌊x⌋₊,?_⟩
  rw [offset,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le h))]
  exact sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)

theorem heavy_loss (ht : 0 < t) (hk : 0 < k)
    (hc : 2*π < (k:ℝ) * coefficient n k i l t) :
    Loss n k l i ∧ Heavy n k i t := by
  have hg := pow_pos (growth_pos ht n) (2*k)
  have hp : 0 < 2*π := by positivity
  rw [coefficient,inv_pow,inv_mul_eq_div,← mul_div_assoc,lt_div_iff₀ hg] at hc
  have h : growth n t ^ (2*k) < (k:ℝ)*(net n k i l * t^i) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hc]
  have h1 := pos_of_mul_pos_right (hg.trans h) (Nat.cast_nonneg k)
  have hz := pos_of_mul_pos_left h1 (pow_pos ht i).le
  rw [net] at hz
  constructor
  · unfold Loss
    have h2 : ((chosenSingle n k).coeff i:ℝ) + (l:ℝ)*(bothStarts n k).coeff i <
        ((chosenEmpty n k).coeff i:ℝ) := by linarith only [hz]
    exact_mod_cast h2
  · have h2 : net n k i l ≤ ((chosenEmpty n k).coeff i:ℝ) :=
      (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
    have h3 : (k:ℝ) ≤ k*(2*(k:ℝ)+1) := le_mul_of_one_le_right (Nat.cast_pos.mpr hk).le
      (le_add_of_nonneg_left (by positivity))
    exact h.le.trans (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (pow_pos ht _).le)
      h1.le (by positivity))

theorem losses (hn : 0 < n) (ht : 0 < t)
    (he : ∀ᶠ k in atTop, (l:ℝ)+1 < excess n k t)
    (hI : ∀ᶠ k in atTop, |offset n t k (I k)| ≤ 1) :
    ∀ᶠ k in atTop, Loss n k l (I k) ∧ Heavy n k (I k) t := by
  obtain ⟨v,hv,h⟩ := positive_local hn ht he hI
  have hg : Tendsto (fun k => (2*π)*Saddle.step k) atTop (𝓝 0) := by
    exact angle_cont (2*π)
  filter_upwards [eventually_gt_atTop 0,hg.eventually_lt h hv] with k hk hle
  apply heavy_loss ht hk
  have hh := mul_lt_mul_of_pos_left hle (show 0 < √(k:ℝ) by positivity)
  rw [Saddle.step,mul_left_comm, mul_inv_cancel₀ (by positivity),mul_one,
    ← mul_assoc,Real.mul_self_sqrt (by positivity)] at hh
  exact hh

theorem all_close (hn : 0 < n) (ht : 0 < t)
    (he : ∀ᶠ k in atTop, (l:ℝ)+1 < excess n k t) :
    ∀ᶠ k in atTop, ∀ i, |offset n t k i| < 1 → Loss n k l i ∧ Heavy n k i t := by
  classical
  let F := fun k i => Loss n k l i ∧ Heavy n k i t
  have h (k : ℕ) : ∃ i, |offset n t k i| < 1 ∧
      (F k i → ∀ j, |offset n t k j| < 1 → F k j) := by
    by_cases hx : ∀ j, |offset n t k j| < 1 → F k j
    · obtain ⟨i,hi⟩ := floor_close hn ht k
      exact ⟨i,hi,fun _ => hx⟩
    push Not at hx
    obtain ⟨i,hi,hj⟩ := hx
    exact ⟨i,hi,fun hq => (hj hq).elim⟩
  choose I hI hI' using h
  filter_upwards [losses hn ht he (I:=I) (Eventually.of_forall fun k => (hI k).le)] with k hk
  exact hI' k hk

end
end Theory.KitaevCut.Band
