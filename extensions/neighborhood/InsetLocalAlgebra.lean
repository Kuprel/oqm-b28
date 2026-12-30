import InsetLocalMargin
import InsetCubic

/-!
# Variation of the bounded derivative and the full residual
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Theory.KitaevCut.Inset.Neighborhood
open Ends Galerkin Transfer Filter Topology Finset Matrix
noncomputable section

variable {r e t : ℝ} {p q a b u : Series} {n : ℕ}

variable {W F : Series} {K L : ℝ}

theorem at_scale (hu : AtMost r K u) (c : ℝ) : AtMost r (|c| *K) (c • u) := by
  refine ⟨mul_nonneg (abs_nonneg _) hu.nonneg,fun S => ?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu.bound S) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply le_of_eq
  exact sum_congr rfl (fun i _ => by rw [size_smul]; ring)

theorem at_sub (hu : AtMost r K u) (ha : AtMost r L a) (hr : 0 ≤ r) :
    AtMost r (K+L) (u-a) := by rw [sub_eq_add_neg]; exact hu.add ha.neg hr

theorem restrict_margin (h : Margin r W) (hr : 0 ≤ r) : Weighted r W := by
  obtain ⟨s,hs,hw⟩ := h
  exact hw.restrict hr hs.le

theorem mul_margin (h : Margin r W) (c : ℝ) : Margin r (c • W) := by
  obtain ⟨s,hs,hw⟩ := h
  exact ⟨s,hs,hw.smul c⟩

theorem deriv_weight (hw : Margin r W) (hu : Margin r u)
    (hr : 1 < r) (he : e ∈ Set.Icc (0:ℝ) 1) : Weighted r (derivG e W u) := by
  have h0 : 0 ≤ r := by linarith
  obtain ⟨_,h⟩ := hw.changes hr e
  have z := (h.bound h0 (amp_ball (restrict_margin hu h0))).weighted.add
    (restrict_margin (plus_margin hu h0 he) h0) h0
  rwa [Galerkin.remainder,sub_add_cancel] at z

theorem bil_scale_left (e t : ℝ) (W F : Series) :
    bil e (t • W) F = t • bil e W F := by
  simp only [bil,right_smul,Inset.smul_mul]
  module

theorem bil_scale_right (e t : ℝ) (W F : Series) :
    bil e W (t • F) = t • bil e W F := by
  simp only [bil,left_smul,Inset.mul_smul]
  module

theorem residual_weight (hw : Margin r W)
    (hr : 1 < r) (he : e ∈ Set.Icc (0:ℝ) 1) : Weighted r (G e W) := by
  have h : G e W = derivG e ((1/2:ℝ) • W) W := by
    rw [G_eq,derivG,bil_scale_left,bil_scale_right]
    module
  rw [h]
  exact deriv_weight (mul_margin hw _) hw hr he

theorem bil_weight (hw : Margin r W) (hr : 1 < r)
    (he : e ∈ Set.Icc (0:ℝ) 1) : Weighted r (bil e W W) := by
  have h : bil e W W = derivG e W W - G e W := by
    rw [G_eq,derivG]
    abel
  rw [h]
  exact wsub (by linarith) (deriv_weight hw hw hr he) (residual_weight hw hr he)

theorem plus_affine (e t : ℝ) (u : Series) :
    plus (e+t) u = plus e u + t • (plus 1 u - plus 0 u) := by
  simp only [plus,Machine.charge_affine]
  module

theorem bounded_affine (e t : ℝ) (W u : Series) :
    Galerkin.remainder (e+t) W u = Galerkin.remainder e W u + t • (Galerkin.remainder 1 W u - Galerkin.remainder 0 W u) := by
  have ha (g h : Series) : stripRight (g+h) = stripRight g + stripRight h := rfl
  have hs (s : ℝ) (g : Series) : stripRight (s • g) = s • stripRight g := rfl
  simp only [Galerkin.remainder,derivG,base,bil,plus_affine,rightRun,ha,hs,Inset.add_mul,Inset.smul_mul]
  module

theorem bounded_line (e t : ℝ) (hr : 1 < r) (hw : Weighted r W) (hf : Weighted r F) (u : Series) :
    Galerkin.remainder e (W+t • F) u = Galerkin.remainder e W u +
      t • (Galerkin.remainder e (W+F) u - Galerkin.remainder e W u) := by
  simp only [Galerkin.remainder,derivG_change e u (hw.decay hr) (hf.decay hr),
    derivG_change e u (hw.decay hr) ((hf.smul t).decay hr),bil_scale_left,bil_scale_right]
  module

end
end Theory.KitaevCut.Inset.Neighborhood
