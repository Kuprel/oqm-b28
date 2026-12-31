import CrowdingSupport

/-!
# Uniform strict convexity in the logarithm of the coupling
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Crowding
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

theorem growth_cont (hn : 0 < n) (ht : 0 < t) :
    ContinuousAt (growth n) t := by
  obtain ⟨u,hu⟩ := witness n ht
  have hb : t < t+1 := by linarith
  obtain ⟨v,hv⟩ := witness n (ht.trans hb)
  have hc : Continuous (fun a : ℝ => mass u + a * marks u) := by fun_prop
  have hd : Continuous (fun a : ℝ => growth n t + max 0 (a-t) * marks v) := by
    have hh : Continuous (fun a : ℝ => max 0 (a-t)) :=
      continuous_const.max (continuous_id.sub continuous_const)
    exact (continuous_const (y := growth n t)).add (hh.mul (continuous_const (y := marks v)))
  have hc' := hc.tendsto t
  have hd' := hd.tendsto t
  rw [hit ht hu] at hc'
  simp only [sub_self,max_self,zero_mul,add_zero] at hd'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc' hd'
  · filter_upwards [Ioi_mem_nhds ht] with a ha using support ha hu.unit
  filter_upwards [Ioo_mem_nhds ht hb] with a ha
  obtain ⟨w,hw⟩ := witness n ha.1
  have hh := support ht hw.unit
  rw [← hit ha.1 hw]
  linarith only [hh,(mul_le_mul_of_nonneg_right (le_max_right 0 (a-t))
    (marks_pos hn ha.1 hw).le).trans (mul_le_mul_of_nonneg_left
      (marks_order ha.2 ha.1 hw hv) (le_max_left 0 _))]

theorem bend (ht : 0 < t) (hu : Good (D t n) u (signed n t))
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (he : t = x*y) :
    (growth n t)^2 + marks u * (y-x)^2 ≤ growth n (x^2) * growth n (y^2) := by
  have hx' := support (sq_pos_of_pos hx) hu.unit
  have hy' := support (sq_pos_of_pos hy) hu.unit
  have h0 := marks_pos hn ht hu
  have hm := mass_ge hu
  have h1 := mul_le_mul hx' hy' (by positivity : 0 ≤ mass u + y^2 * marks u)
    (growth_pos (sq_pos_of_pos hx) n).le
  rw [← hit ht hu,he]
  linarith only [h1,mul_le_mul_of_nonneg_right hm
    (mul_nonneg h0.le (sq_nonneg (y-x)))]

theorem curvature (hn : 0 < n) (ha : 0 < a) (b : ℝ) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, 0 < x → 0 < y → a < x*y → x*y ≤ b →
      (1 + δ * (y-x)^2) * (growth n (x*y))^2 ≤ growth n (x^2) * growth n (y^2) := by
  obtain ⟨v,hv⟩ := witness n ha
  have hm := marks_pos hn ha hv
  have hg := growth_pos hb n
  refine ⟨marks v/(growth n b)^2,by positivity,fun x y hx hy hxy hb' => ?_⟩
  obtain ⟨u,hu⟩ := witness n (ha.trans hxy)
  have h := marks_order hxy ha hv hu
  have ht := growth_pos (ha.trans hxy) n
  have hk : marks v/(growth n b)^2 * (growth n (x*y))^2 ≤ marks u := by
    refine le_trans ?_ h
    have hh := pow_le_pow_left₀ ht.le (growth_mono hn (ha.trans hxy) hb') 2
    apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ marks v/(growth n b)^2 by positivity)).trans_eq
    exact div_mul_cancel₀ _ (by positivity)
  refine le_trans ?_ (bend (ha.trans hxy) hu hn hx hy rfl)
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (y-x))]

end
end Theory.KitaevCut.Crowding
