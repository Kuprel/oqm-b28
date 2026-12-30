import InsetLocalAlgebra

/-!
# Continuous majorants for the residual and bounded derivative errors
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Theory.KitaevCut.Inset.Neighborhood
open Ends Galerkin Transfer Filter Topology Finset Matrix
noncomputable section

variable {r e t : ℝ} {p q a b u : Series} {n : ℕ}

variable {W F : Series} {R : ℝ}

/-- All coefficients in the perturbation polynomial are fixed bounded operators.
The moment estimate is used only on this finite set. -/
theorem variation_bound (hr : 1 < r) (hw : Margin r W) (hf : Margin r F) (e : ℝ) :
    ∃ L : ℝ → ℝ, Continuous L ∧ L 0 = 0 ∧
    ∀ (t : ℝ) {u : Series}, Weighted r u → AtMost r (L t * amp r u)
      (Galerkin.remainder (e+t) (W+t • F) u - Galerkin.remainder e W u) := by
  have h0 : 0 ≤ r := by linarith
  have hs := hw.line hf hr 1
  rw [one_smul] at hs
  obtain ⟨E,hE⟩ := hw.changes hr e
  obtain ⟨A,hA⟩ := hw.changes hr 1
  obtain ⟨B,hB⟩ := hw.changes hr 0
  obtain ⟨D,hD⟩ := hs.changes hr e
  obtain ⟨P,hP⟩ := hs.changes hr 1
  obtain ⟨Q,hQ⟩ := hs.changes hr 0
  refine ⟨fun t => |t| * (A+B) + |t| * ((D+E)+|t| * ((P+Q)+(A+B))),
    by fun_prop,by simp,fun t {u} hu => ?_⟩
  have h := amp_ball hu
  have h1 := at_sub (hA.bound h0 h) (hB.bound h0 h) h0
  have h2 := at_sub (hD.bound h0 h) (hE.bound h0 h) h0
  have h3 := at_sub (at_sub (hP.bound h0 h) (hQ.bound h0 h) h0) h1 h0
  have hd := (at_scale h1 t).add (at_scale (h2.add (at_scale h3 t) h0) t) h0
  rw [bounded_line _ t hr (restrict_margin hw h0) (restrict_margin hf h0)]
  simp only [bounded_affine e t]
  convert hd using 1
  · ring
  · module

theorem residual_bound (hr : 1 < r) (hw : Margin r W) (hf : Margin r F)
    (he : e ∈ Set.Icc (0:ℝ) 1) (hh : AtMost r R (G e W)) :
    ∃ L : ℝ → ℝ, Continuous L ∧ L 0 = R ∧ ∀ t,
      AtMost r (L t) (G (e+t) (W+t • F)) := by
  have h0 : 0 ≤ r := by linarith
  have hl : (0:ℝ) ∈ Set.Icc 0 1 := by norm_num
  have ht : (1:ℝ) ∈ Set.Icc 0 1 := by norm_num
  obtain ⟨B,hB⟩ := ((deriv_weight hw hf hr he).add
    (wsub h0 (residual_weight hw hr ht) (residual_weight hw hr hl)) h0).bounded
  obtain ⟨C,hC⟩ := ((bil_weight hf hr he).add
    (wsub h0 (deriv_weight hw hf hr ht) (deriv_weight hw hf hr hl)) h0).bounded
  obtain ⟨D,hD⟩ := (wsub h0 (bil_weight hf hr ht) (bil_weight hf hr hl)).bounded
  refine ⟨fun t => R + |t| * B + |t^2| * C + |t^3| * D,by fun_prop,by simp,fun t => ?_⟩
  have h := ((hh.add (at_scale hB t) h0).add (at_scale hC (t^2)) h0).add
    (at_scale hD (t^3)) h0
  simp only [Machine.affine e t, Machine.quadratic hr (restrict_margin hw h0) (restrict_margin hf h0)]
  convert h using 1
  module

end
end Theory.KitaevCut.Inset.Neighborhood
