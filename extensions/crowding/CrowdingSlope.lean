import CascadePower

/-!
# An interval of strict drops at one fixed cut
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

theorem steep_piece (hx : 0 < x) (hr : x < r) (hr' : r ≤ 1)
    (h : rate x d * (r-x) < height n z x - height n z r) :
    ∃ a b, x ≤ a ∧ a < b ∧ b ≤ r ∧ ((n:ℝ)+1)*(b-a) ≤ 1 ∧
      rate x d * (b-a) < height n z a - height n z b := by
  let f := clip n x r
  have he : ∑ i ∈ range (n+1), rate x d * (f (i+1) - f i) <
      ∑ i ∈ range (n+1), (height n z (f i) - height n z (f (i+1))) := by
    obtain ⟨hl,hu⟩ := grid_ends hx hr.le hr' n
    rw [← Finset.mul_sum,sum_range_sub f,sum_range_sub' (fun i => height n z (f i))]
    dsimp only [f]
    rw [hl,hu]
    exact h
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt he
  obtain ⟨hs,hl⟩ := step_size n i x r
  refine ⟨f i,f (i+1),(clip_inside hr.le n i).1,?_,(clip_inside hr.le n (i+1)).2,hl,hi⟩
  apply lt_of_le_of_ne (sub_nonneg.mp hs)
  intro eq
  change f i = f (i+1) at eq
  simp [eq] at hi

theorem nearby (hb : 0 < b) (hz : 9 ≤ z)
    (h : rate x d * (b-a) < height n z a - height n z b) :
    ∀ᶠ t in 𝓝 b, rate x d * (t-a) < height n z a - height n z t := by
  obtain ⟨u,hu⟩ := witness n hb
  let f := fun t : ℝ => (signed n b)^2 - 2*(b-t)*signed n b*
    (u ⬝ᵥ (direction n *ᵥ u)) + ((n:ℝ)+1)*(b-t)^2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hp : ∀ t, 0 < max z (f t) := fun t =>
    (show (0:ℝ) < z by linarith).trans_le (le_max_left _ _)
  have hc : Continuous (fun t => height n z a - rate x d * (t-a) - Real.log (max z (f t))) := by
    exact Continuous.sub (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
      ((continuous_const.max hf).log (fun t => (hp t).ne'))
  have hh : 0 < height n z a - rate x d * (b-a) - Real.log (max z (f b)) := by
    have he : Real.log (max z (f b)) = height n z b := by simp [f,height]
    rw [he]; linarith only [h]
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hh),
    Ioi_mem_nhds hb] with t ht hbt
  change 0 < height n z a - rate x d * (t-a) - Real.log (max z (f t)) at ht
  have ht' : height n z t ≤ Real.log (max z (f t)) :=
    Real.log_le_log ((show 0 < z by linarith).trans_le (le_max_left _ _))
      (max_le_max le_rfl (parabola hbt hu))
  linarith only [ht,ht']

theorem subinterval (hn : 0 < n) (hx : 0 < x) (hr : x < r) (hr' : r ≤ 1)
    (hz : 9 ≤ z) (hd : 0 ≤ d)
    (h : rate x d * (r-x) < height n z x - height n z r) :
    ∃ p q, x ≤ p ∧ p < q ∧ q ≤ r ∧
      ∀ t ∈ Ioo p q, ∀ᶠ k in atTop, d < excess n k t := by
  obtain ⟨a,b,ha,hab,hb,hl,hh⟩ := steep_piece hx hr hr' h
  obtain ⟨l,r',⟨hlb,hbr⟩,hc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (nearby ((hx.trans_le ha).trans hab) hz hh)
  refine ⟨max a l,b,ha.trans (le_max_left _ _),max_lt hab hlb,hb,fun t ht => ?_⟩
  obtain ⟨hat,hlt⟩ := max_lt_iff.mp ht.1
  have hnt : ((n:ℝ)+1)*(t-a) ≤ 1 := le_trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le a) (by positivity)) hl
  have ht' := hc (show t ∈ Ioo l r' from ⟨hlt,ht.2.trans hbr⟩)
  filter_upwards [ready hn ((hx.trans_le ha).trans hat)] with k hk
  exact lt_of_not_ge fun he =>
    (small_excess hn hx ha (sub_nonneg.mpr hat.le) hnt hd hz hk he).not_gt ht'

end
end Theory.KitaevCut.Crowding
