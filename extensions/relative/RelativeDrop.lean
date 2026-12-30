import FallSign

/-!
# Finding a short drop relative to the level at its right endpoint

The maximum of an exponentially weighted level is attained away from
a zero at the right endpoint. Comparison with that maximum gives an
arbitrarily large multiple of the level in the secant estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Relative
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {a b r s t c d p K x y z k : ℝ}

theorem continuous_limit (ha : 0 < a) : ContinuousOn limit (Icc a b) := by
  have h : ContinuousOn bulk (Icc a b) :=
    bulk_continuous.mono fun _ hx => le_trans ha.le hx.1
  have h1 : ContinuousOn (fun t : ℝ => t/(2+t)) (Icc a b) := by
    refine continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_
    exact fun t ht => ne_of_gt (by change 0 < 2 + t; linarith [ht.1])
  unfold limit
  exact (continuousOn_id.mul ((continuousOn_const.mul h).sqrt.div h1 fun t ht =>
    (div_pos (ha.trans_le ht.1) (by linarith [ht.1])).ne')).pow 2

theorem tilted (ha : 0 < a) (hab : a < b) (hp : 0 < limit a) (hz : limit b = 0)
    (K : ℝ) : ∃ x ∈ Ico a b, 0 < limit x ∧
      ∀ y ∈ Icc x b, K*(y-x)*limit y ≤ limit x - limit y := by
  let F : ℝ → ℝ := fun x => Real.exp (K*x) * limit x
  have hf : ContinuousOn F (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuous_limit ha)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf
  have h0 : 0 < F a := mul_pos (Real.exp_pos _) hp
  have hx0 := h0.trans_le (hm (left_mem_Icc.mpr hab.le))
  have hp' : 0 < limit x := pos_of_mul_pos_right hx0 (Real.exp_pos _).le
  have hl : x < b := hx.2.lt_of_ne fun e => hp'.ne' (e.symm ▸ hz)
  refine ⟨x,⟨hx.1,hl⟩,hp',fun y hy => ?_⟩
  have he : Real.exp (K*x) * (Real.exp (K*(y-x)) * limit y) ≤
      Real.exp (K*x) * limit x := by
    rw [← mul_assoc,← Real.exp_add,show K*x + K*(y-x) = K*y by ring]
    exact hm (show y ∈ Icc a b from ⟨hx.1.trans hy.1,hy.2⟩)
  have hh := (mul_le_mul_iff_right₀ (Real.exp_pos (K*x))).mp he
  have hl' : 0 ≤ limit y := sq_nonneg _
  linarith only [hh,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (K*(y-x))) hl']

theorem short_relative (ha : 0 < a) (hab : a < b) (hp : 0 < limit a) (hz : limit b = 0)
    (hK : 0 < K) : ∃ x y : ℝ, a ≤ x ∧ x < y ∧ y < b ∧ 0 < limit y ∧
      y-x ≤ K * limit y ∧ 8*(K * limit y)*(y-x) ≤ limit x - limit y := by
  obtain ⟨x,hx,hp',h⟩ := tilted ha hab hp hz (8*K)
  have hc := (continuous_limit (b := b) (a := a/2) (by positivity)).continuousAt
    (Icc_mem_nhds (by linarith [hx.1] : a/2 < x) hx.2)
  have hv : ∀ᶠ y in 𝓝 x, y-x < K * limit y := by
    have hl : ContinuousAt (fun y : ℝ => y-x) x := by fun_prop
    have hr : ContinuousAt (fun y : ℝ => K * limit y) x := continuousAt_const.mul hc
    exact hl.eventually_lt hr (show x-x < K * limit x by rw [sub_self]; exact mul_pos hK hp')
  have hnear : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x b := Ioo_mem_nhdsGT hx.2
  obtain ⟨y,⟨hxy,hyb⟩,hs⟩ := (hnear.and (hv.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨x,y,hx.1,hxy,hyb,pos_of_mul_pos_right ((sub_pos.mpr hxy).trans hs) hK.le,
    le_of_lt hs,?_⟩
  linarith only [h y ⟨hxy.le,hyb.le⟩]

end
end Theory.KitaevCut.Relative
