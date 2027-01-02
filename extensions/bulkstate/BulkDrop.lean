import BulkRise

/-! An open interval of negative field is necessary for a second transition. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
variable {x y a b M K : ℝ}

def weight (y : ℝ) := densityE y * (-Real.log (densityE y))

theorem large_loss (ha : 0 < a) (hay : a < y) (hyx : y < x) (hx : x ≤ 1/2)
    (hK : 0 ≤ K) (hM : 0 < M) (hm : a^2*M = K + 7)
    (he : x-y < densityE y)
    (hr : M/2 * (x-y) * weight y ≤ densityE x - densityE y) :
    field y < -(K * weight y) := by
  have hy : y ∈ Ioc (0:ℝ) (1/2) := ⟨ha.trans hay,hyx.le.trans hx⟩
  have hxy := sub_pos.mpr hyx
  have e := hxy.trans he
  have h : densityE y ≤ 2*weight y := by
    unfold weight
    linarith only [mul_le_mul_of_nonneg_right (log_lower (Ioc_subset_Icc_self hy) e) e.le]
  have hw : 0 < weight y := by linarith only [e,h]
  have u := trial hy ⟨hy.1.trans hyx,hx⟩
  have v : 0 ≤ densityE x - densityE y :=
    le_trans (by positivity) hr
  have c : (x-y)*((K+7)*weight y) ≤
      (x-y)*(2*(x+y)*densityE y - 2*x*field y + (x-y)) := by
    rw [← hm]
    refine le_trans ?_ u
    have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hay.le 2) v
    linarith only [z,mul_le_mul_of_nonneg_left hr (sq_nonneg a)]
  have b := (mul_le_mul_iff_right₀ hxy).mp c
  by_contra! p
  have t := mul_le_mul_of_nonneg_left p (hy.1.trans hyx).le
  have j := mul_le_mul_of_nonneg_right hx (mul_nonneg hK hw.le)
  have l := mul_le_mul_of_nonneg_right (show x+y ≤ 1 by linarith only [hyx,hx]) e.le
  linarith only [b,h,t,j,l,hw,he]

theorem loss_interval (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2)
    (hz : densityE a = 0) (he : 0 < densityE b) (hK : 0 ≤ K) :
    ∃ u v : ℝ, a < u ∧ u < v ∧ v ≤ b ∧
      ∀ y ∈ Ioo u v, 0 < densityE y ∧ field y < -(K * weight y) := by
  let M := (K+7)/a^2
  have hM : 0 < M := by unfold M; positivity
  have hm : a^2*M = K+7 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨x,⟨hax,hxb⟩,hp,hh⟩ := rising_point ha hab hb hz he M
  have hx : x < 1/2 := (hxb.trans hb).lt_of_ne fun h => hp.ne' (h.symm ▸ density_half)
  have hc := density_continuous.continuousAt (Icc_mem_nhds (ha.trans hax) hx)
  have c₁ : ∀ᶠ y in 𝓝 x, x-y < densityE y :=
    (continuousAt_const.sub continuousAt_id).eventually_lt hc (by simpa using hp)
  have c₂ : ∀ᶠ y in 𝓝 x, M*(x-y) < 1 :=
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).eventually_lt
      continuousAt_const (by simp)
  have s : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo a x ∧ x-y < densityE y ∧ M*(x-y) < 1 :=
    (show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo a x from Ioo_mem_nhdsLT hax).and
      ((c₁.and c₂).filter_mono nhdsWithin_le_nhds)
  obtain ⟨d,hd,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp s
  obtain ⟨u,h₁,h₂⟩ := exists_between (max_lt hax (show d < x from hd))
  refine ⟨u,x,(le_max_left _ _).trans_lt h₁,h₂,hxb,?_⟩
  intro y hy
  obtain ⟨⟨hay,hyx⟩,he',hl⟩ := h ⟨(le_max_right _ _).trans_lt (h₁.trans hy.1),hy.2⟩
  have e := (sub_pos.mpr hyx).trans he'
  have hu := rising_log hM hyx hl.le ⟨(ha.trans hay).le,(hyx.trans hx).le⟩ e hp
    (hh y ⟨hay.le,hyx.le.trans hxb⟩)
  exact ⟨e, large_loss ha hay hyx hx.le hK hM hm he' hu⟩

end
end Theory.KitaevBlock.Bulk
