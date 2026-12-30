import RelativeDrop

/-!
# A uniform obstruction to any fixed relative bound

The multiple of the trial cost is prescribed before we choose the
coupling interval. The margin and the trial tolerance are uniform in
the length and the point of the interval.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Relative
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {a b r s t c d p K x y z k : ℝ}

theorem upper_near (ha : 0 < a) (hab : a < b) (hw : b-a ≤ k)
    (hd : 7*k*(b-a) ≤ level a n - level b n) (ht : t ∈ Icc b (b+k)) :
    level t n ≤ level b n := by
  have hb := ha.trans hab
  obtain ⟨v,s,hv⟩ := exists_arm hb n
  have h := ground_change (hb.trans_le ht.1) hb hv
  have he := at_right ha hab hw hd hv
  have ht₀ := sub_nonneg.mpr ht.1
  have htk : t-b ≤ k := by linarith [ht.2]
  linarith only [h,mul_le_mul_of_nonneg_left he ht₀,
    mul_le_mul_of_nonneg_left htk ht₀,mul_nonneg ht₀ (ht₀.trans htk)]

theorem interval (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (hK : 0 ≤ K) :
    ∃ b c r : ℝ, rootLimit < b ∧ b < c ∧ c < lastLimit ∧ 0 < r ∧
      ∀ᶠ n in atTop, firstRoot n < b ∧ c < lastRoot n ∧
        ∀ t ∈ Icc b c, ∀ u : Cube n → ℝ, u ⬝ᵥ u = 1 →
          cost t u ≤ level t n + r → response t u + 2*K*cost t u ≤ -2*r := by
  obtain ⟨x,hx,hx'⟩ := positive_interior hp fail
  have hx₀ := rootLimit_mem.1.trans_lt hx.1
  have hz := (limit_zero_iff (hx₀.trans hx.2)).mpr lastLimit_zero
  obtain ⟨a,b,ha,hab,hb,hb',hw,hd⟩ :=
    short_relative hx₀ hx.2 hx' hz (show 0 < 4*(K+1) by positivity)
  let k := 4*(K+1)*limit b
  have hk : 0 < k := by unfold k; positivity
  have ha₀ := hx₀.trans_le ha
  have hb₀ := ha₀.trans hab
  let c := min (b+k) ((b+lastLimit)/2)
  have hbc : b < c := lt_min (by linarith) (by linarith)
  have hc : c < lastLimit := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hroot := (hx.1.trans_le ha).trans hab
  let r := min (limit b) (k*(b-a))
  have hr := lt_min hb' (mul_pos hk (sub_pos.mpr hab))
  have hsmall : r ≤ limit b := min_le_left _ _
  refine ⟨b,c,r,hroot,hbc,hc,hr,?_⟩
  filter_upwards [persistent_drop ha₀ hab hk hd, firstRoot_tendsto.eventually
    (Iio_mem_nhds hroot), (level_limit hb₀).eventually
      (Iio_mem_nhds (show limit b < 2*limit b by linarith))] with n hn hn' hbn
  refine ⟨hn',hc.trans (lastLimit_lt n),fun t ht u hu hcu => ?_⟩
  have ht' : t ∈ Icc b (b+k) := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have hh := upper_near ha₀ hab hw hn ht'
  change level b n < 2*limit b at hbn
  have hcu' : cost t u ≤ 3*limit b := by linarith only [hh,hcu,hbn,hsmall]
  have hn' := negative_trial ha₀ hab hw hn ht' hu
    (hcu.trans (add_le_add_right (min_le_right _ _) _))
  linarith only [hn',mul_le_mul_of_nonneg_left hcu' hK,
    mul_nonneg hK hb'.le,hsmall,hb']

end
end Theory.KitaevCut.Relative
