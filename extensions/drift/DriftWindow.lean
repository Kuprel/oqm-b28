import DriftCost

/-!
# A drop bounded away from zero in the reciprocal coupling
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Splice Descent Relative
open scoped Real

variable {x d : ℝ}

/-- Keep the initial point of the positive phase below the whole interval. -/
theorem after_point (hx : x ∈ Ioo rootLimit lastLimit)
    (hx' : 0 < Descent.limit x) (hK : 0 ≤ K) :
    ∃ b c r : ℝ, x < b ∧ b < c ∧ c < lastLimit ∧ 0 < r ∧
      ∀ᶠ n in atTop, firstRoot n < b ∧ c < lastRoot n ∧
        ∀ t ∈ Icc b c, ∀ u : Cube n → ℝ, u ⬝ᵥ u = 1 →
          Descent.cost t u ≤ Descent.level t n + r →
          response t u + 2*K*Descent.cost t u ≤ -2*r := by
  have hx₀ := rootLimit_mem.1.trans_lt hx.1
  have hz := (limit_zero_iff (hx₀.trans hx.2)).mpr lastLimit_zero
  obtain ⟨a,b,ha,hab,hb,hb',hw,hd⟩ :=
    short_relative hx₀ hx.2 hx' hz (show 0 < 4*(K+1) by positivity)
  let k := 4*(K+1)*Descent.limit b
  have hk : 0 < k := by unfold k; positivity
  have ha₀ := hx₀.trans_le ha
  have hb₀ := ha₀.trans hab
  let c := min (b+k) ((b+lastLimit)/2)
  have hbc : b < c := lt_min (by linarith) (by linarith)
  have hc : c < lastLimit := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hroot := (hx.1.trans_le ha).trans hab
  let r := min (Descent.limit b) (k*(b-a))
  have hr := lt_min hb' (mul_pos hk (sub_pos.mpr hab))
  have hsmall : r ≤ Descent.limit b := min_le_left _ _
  refine ⟨b,c,r,ha.trans_lt hab,hbc,hc,hr,?_⟩
  filter_upwards [persistent_drop ha₀ hab hk hd, firstRoot_tendsto.eventually
    (Iio_mem_nhds hroot), (Descent.level_limit hb₀).eventually
      (Iio_mem_nhds (show Descent.limit b < 2*Descent.limit b by linarith))] with n hn hn' hbn
  refine ⟨hn',hc.trans (lastLimit_lt n),fun t ht u hu hcu => ?_⟩
  have ht' : t ∈ Icc b (b+k) := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have hh := upper_near ha₀ hab hw hn ht'
  change Descent.level b n < 2*Descent.limit b at hbn
  have hcu' : Descent.cost t u ≤ 3*Descent.limit b := by linarith only [hh,hcu,hbn,hsmall]
  have hn' := negative_trial ha₀ hab hw hn ht' hu
    (hcu.trans (add_le_add_right (min_le_right _ _) _))
  linarith only [hn',mul_le_mul_of_nonneg_left hcu' hK,
    mul_nonneg hK hb'.le,hsmall,hb']

end
end Theory.KitaevCut.Drift
