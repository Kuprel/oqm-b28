import FractionSpread

/-!
# An interval ending before any prescribed return to zero
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Fraction
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Descent Relative
variable {x y w d : ℝ}

theorem strong (hx : 0 < x) (hxt : x ≤ t) (ht : t ≤ 1) (hd : 0 ≤ d)
    (hn : 0 < n) (hr : 0 < r) (hw : 8 ≤ r * √((n:ℝ)+1))
    (h : ∀ u : Cube n → ℝ, u ⬝ᵥ u = 1 → Descent.cost t u ≤ Descent.level t n + r →
      response t u + 2*(16*d/x)*Descent.cost t u ≤ -2*r) :
    ∀ᶠ k in atTop, d < excess n k t := by
  have ht₀ := hx.trans_le hxt
  obtain ⟨u,hu⟩ := witness n ht₀
  have he := h u hu.unit (near_cost ht₀ ht hu hw)
  have hs := steep ht₀ hu (by positivity : 0 ≤ 16*d/x) hr hw he
  have hh := Drift.loss hx hxt hd hu hs.1 hs.2
  refine (excess_limit hn ht₀ hu).eventually (Ioi_mem_nhds ?_)
  rw [lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) (odds_positive hn ht₀ hu))]
  linarith only [hh]

theorem force (hx : 0 < x) (hxr : x < r) (hr : r ≤ 1)
    (hx' : 0 < Descent.limit x) (hz : bulk r = 0) (hd : 0 ≤ d) :
    ∃ b c : ℝ, x < b ∧ b < c ∧ c < r ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc b c, ∀ᶠ k in atTop, d < excess n k t := by
  let K := 16*d/x
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨a,b,ha,hab,hb,hb',hw,hd'⟩ :=
    short_relative hx hxr hx' ((limit_zero_iff (hx.trans hxr)).mpr hz)
      (show 0 < 4*(K+1) by positivity)
  let k := 4*(K+1)*Descent.limit b
  have hk : 0 < k := by unfold k; positivity
  have ha₀ := hx.trans_le ha
  have hb₀ := ha₀.trans hab
  let c := min (b+k) ((b+r)/2)
  have hbc : b < c := lt_min (by linarith) (by linarith)
  have hc : c < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let z := min (Descent.limit b) (k*(b-a))
  have hz' : 0 < z := lt_min hb' (mul_pos hk (sub_pos.mpr hab))
  have hsmall : z ≤ Descent.limit b := min_le_left _ _
  refine ⟨b,c,ha.trans_lt hab,hbc,hc,?_⟩
  filter_upwards [persistent_drop ha₀ hab hk hd',eventually_gt_atTop 0,
    (Real.tendsto_sqrt_atTop.comp volume).eventually (eventually_ge_atTop (8/z)),
    (Descent.level_limit hb₀).eventually
      (Iio_mem_nhds (show Descent.limit b < 2*Descent.limit b by linarith))]
      with n hn hn' hnz hbn t ht
  have hwz : 8 ≤ z * √((n:ℝ)+1) := by rw [mul_comm]; exact (div_le_iff₀ hz').mp hnz
  refine strong hx ((ha.trans hab.le).trans ht.1) (ht.2.trans (hc.le.trans hr))
    hd hn' hz' hwz ?_
  intro u hu hcu
  have ht' : t ∈ Icc b (b+k) := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have hh := upper_near ha₀ hab hw hn ht'
  change Descent.level b n < 2*Descent.limit b at hbn
  have hcu' : Descent.cost t u ≤ 3*Descent.limit b := by linarith only [hh,hcu,hbn,hsmall]
  have hh' := negative_trial ha₀ hab hw hn ht' hu
    (hcu.trans (add_le_add_right (min_le_right _ _) _))
  change response t u + 2*K*Descent.cost t u ≤ -2*z
  linarith only [hh',mul_le_mul_of_nonneg_left hcu' hK,mul_nonneg hK hb'.le,hsmall,hb']

end
end Theory.KitaevCut.Fraction
