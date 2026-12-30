import RenewalRemainder

/-!
# The strict matrix contraction supplies the larger radius

No explicit margin is needed. For a line of starting series take
the smaller of the two available larger radii. This works for every
parameter on the line.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Filter Topology Machine Galerkin
noncomputable section

namespace Machine.Model

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Model E} {r : ℝ}

theorem Contraction.expand (h : M.Contraction r) (hr : 1 < r) :
    ∃ s, r < s ∧ M.Contraction s := by
  obtain ⟨θ,h0,ht,hc⟩ := h
  have r0 : 0 < r := by linarith
  have hl : ∀ᶠ s : ℝ in 𝓝[>] r, s^2*θ < r^2 := by
    have hh : Continuous (fun s : ℝ => s^2*θ) := by fun_prop
    exact (hh.continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (show r^2*θ < r^2 by nlinarith [mul_pos (pow_pos r0 2) (sub_pos.mpr ht)])))
  obtain ⟨s,hs,hb⟩ := (hl.and self_mem_nhdsWithin).exists
  refine ⟨s,hb,s^2*θ/r^2,by positivity,(div_lt_one (by positivity)).mpr hs,fun z => ?_⟩
  have hk := mul_le_mul_of_nonneg_left (hc z) (sq_nonneg s)
  unfold push at hk ⊢
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

variable [FiniteDimensional ℝ E]

theorem Contraction.margin (h : M.Contraction r) (hr : 1 < r) :
    ∃ s, r < s ∧ Weighted s M.W := by
  obtain ⟨s,hs,hc⟩ := h.expand hr
  exact ⟨s,hs,hc.weighted⟩

end Machine.Model

namespace Transfer

def Margin (r : ℝ) (W : Series) := ∃ s, r < s ∧ Weighted s W

variable {r t : ℝ} {W H : Series}

theorem Margin.line (hw : Margin r W) (hh : Margin r H) (hr : 1 < r) (a : ℝ) :
    Margin r (W+a • H) := by
  obtain ⟨s,hs,ws⟩ := hw
  obtain ⟨u,hu,wu⟩ := hh
  have hl := lt_min hs hu
  have hm : 0 ≤ min s u := by linarith
  exact ⟨_,hl,(ws.restrict hm (min_le_left _ _)).add
    ((wu.restrict hm (min_le_right _ _)).smul a) hm⟩

theorem Margin.below (hw : Margin r W) (hh : t ≤ r) : Margin t W := by
  obtain ⟨s,hs,ws⟩ := hw
  exact ⟨s,hh.trans_lt hs,ws⟩

theorem Margin.changes (hw : Margin r W) (hr : 1 < r) (e : ℝ) :
    ∃ D, Moment r D (remainder e W) := by
  obtain ⟨s,hs,ws⟩ := hw
  exact first_moment e hr hs ws

end Transfer
end
end Theory.KitaevCut.Renewal
