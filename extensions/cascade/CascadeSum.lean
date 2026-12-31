import CascadeGrid

/-!
# Counting large excesses by telescoping the energy estimate
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cascade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

open scoped Classical

theorem grid_step (hn : 0 < n) (hx : 0 < x) (hr : x < r) (hb : bulk r = 0)
    (hi : Ready n k (point n i)) (hd : 0 ≤ d) (hg : 0 ≤ g) (hz : 9 ≤ z)
    (he : (n:ℝ)+1 ≤ z * Real.exp g ^ 2) :
    height n z (clip n x r i) - height n z (clip n x r (i+1)) ≤
      rate x d * (clip n x r (i+1) - clip n x r i) +
      if high n k x r d i then 3*Real.exp g/((n:ℝ)+1) else 0 := by
  obtain ⟨ha,_⟩ := clip_inside hr.le n i
  obtain ⟨_,hb'⟩ := clip_inside hr.le n (i+1)
  obtain ⟨h,hl⟩ := step_size n i x r
  have hc := mul_nonneg (rate_nonneg hx hd) h
  split_ifs with hw
  · apply le_add_of_nonneg_of_le hc
    refine (general_drop (hx.trans_le ha) h hl hz he).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 1+2*Real.exp g by positivity),Real.one_le_exp_iff.mpr hg]
  rw [add_zero]
  rcases h.eq_or_lt with h|h
  · rw [← sub_eq_zero.mp h.symm]
    simp
  rcases hb'.eq_or_lt with he'|he'
  · have hs := (abs_le.mp (endpoint (hx.trans hr) hb n)).2
    rw [← he'] at hs
    exact (short_drop (hx.trans_le ha) h.le hl hz hs).trans hc
  have hm := ha.trans_lt (sub_pos.mp h)
  have ht := clip_point hm he'
  rw [← ht] at hi
  refine small_excess hn hx ha h.le hl hd hz hi (not_lt.mp ?_)
  intro h'
  exact hw (by rw [high,← ht];exact ⟨hm,he',h'⟩)

theorem grid_sum (hn : 0 < n) (hx : 0 < x) (hr : x < r) (hr' : r ≤ 1) (hb : bulk r = 0)
    (hk : ∀ i ∈ range (n+1), Ready n k (point n i)) (hd : 0 ≤ d) (hg : 0 ≤ g) (hz : 9 ≤ z)
    (he : (n:ℝ)+1 ≤ z * Real.exp g ^ 2) :
    height n z x - height n z r ≤ rate x d * (r-x) +
      (tally n k x r d : ℝ) * (3*Real.exp g/((n:ℝ)+1)) := by
  have hs := Finset.sum_le_sum (s := range (n+1))
    (fun i hi => grid_step hn hx hr hb (hk i hi) hd hg hz he)
  obtain ⟨hl,hu⟩ := grid_ends hx hr.le hr' n
  rw [sum_range_sub' (fun j => height n z (clip n x r j)),sum_add_distrib,
    ← Finset.mul_sum,sum_range_sub (clip n x r),← sum_filter,sum_const,nsmul_eq_mul,
    hl,hu] at hs
  exact hs

end
end Theory.KitaevCut.Cascade
