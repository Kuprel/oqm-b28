import InsetLocalExistence

/-!
# Open intervals of zero density and strict bounds for the first zero
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Theory.KitaevCut.Inset.Neighborhood
open Ends Galerkin Transfer Filter Topology Finset Matrix
noncomputable section

variable {r e t : ℝ} {p q a b u : Series} {n : ℕ}

open Set KitaevLimit
variable {α p : ℝ}

theorem density_near (he : 0 < e) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hq : 1/α = 2+e) (h : ∀ᶠ t : ℝ in 𝓝 0, HasSolution (e+t)) :
    ∀ᶠ x : ℝ in 𝓝 α, x ∈ Ioo (0:ℝ) (1/2) ∧ densityE x = 0 := by
  let g (x : ℝ) := 1/x - 2 - e
  have ha0 := ha.1.ne'
  have hc : ContinuousAt g α := by unfold g; fun_prop (disch := assumption)
  have hg : Tendsto g (𝓝 α) (𝓝 0) := by
    simpa only [show g α = 0 by unfold g;rw [hq]; ring] using hc.tendsto
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < e+t :=
    (show Continuous (fun t : ℝ => e+t) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using he))
  filter_upwards [hg.eventually h,hg.eventually hp,Ioo_mem_nhds ha.1 ha.2] with x hx h1 h2
  refine ⟨h2,zero_of_solution h1 h2.1 h2.2 ?_ hx⟩
  have h0 := h2.1.ne'
  unfold g
  field_simp
  ring

theorem interval_zero
    (h : ∀ᶠ x : ℝ in 𝓝 α, x ∈ Ioo (0:ℝ) (1/2) ∧ densityE x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (α-δ) (α+δ), x ∈ Ioo (0:ℝ) (1/2) ∧ densityE x = 0 := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ/2,by positivity,fun x hx => hh ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hx.1,hx.2]

theorem strict_first (hp : IsLeast {x : ℝ | x ∈ Icc 0 (1/2 : ℝ) ∧ densityE x = 0} p)
    (h : ∀ᶠ x : ℝ in 𝓝 α, x ∈ Ioo (0:ℝ) (1/2) ∧ densityE x = 0) : p < α := by
  obtain ⟨δ,hδ,hh⟩ := interval_zero h
  obtain ⟨hx,hz⟩ := hh (α-δ) ⟨le_rfl,by linarith⟩
  exact lt_of_le_of_lt (hp.2 ⟨⟨hx.1.le,hx.2.le⟩,hz⟩) (by linarith)

theorem strict_limit (he : 0 < e)
    (h : ∀ᶠ t : ℝ in 𝓝 0, HasSolution (e+t)) : e < lastLimit := by
  obtain ⟨t,hs,ht⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  have hh := lt_add_of_pos_right e (show 0 < t from ht)
  exact hh.trans_le (le_lastLimit_of_zero (he.trans hh) (bulk_of_solution (he.trans hh) hs))

end
end Theory.KitaevCut.Inset.Neighborhood
