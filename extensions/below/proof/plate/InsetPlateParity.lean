import InsetPlateDual

/-!
# Parity and linear combinations

The unrestricted comparison vector need not have parity. The actual
lift does, so the detectable part of the linear error has fewer entries.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix Ends.Basis Finset
noncomputable section
variable {I J K N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype N]

def aligned (b : Basis J) := ∀ j, b.read () j ≠ 0 → b.tag j = 1

def extraTag (b : Basis J) : Extra J → ℝ :=
  Sum.elim (fun _ => 1) (fun p => if p.1 then -b.tag p.2 else b.tag p.2)

theorem Triple.Fit.pure [DecidableEq I] [DecidableEq J] {a : Basis I} {b : Basis J}
    {x : Triple I J} (h : x.Fit a b) (hb : aligned b) :
    Sector a.tag (extraTag b) 1 (x.spread b) := by
  rintro i (⟨⟩|⟨d,j⟩) hn
  · change a.tag i * 1 = 1
    change (x.x * b.readᵀ) i () ≠ 0 at hn
    rw [Matrix.mul_apply] at hn
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hv := hb j (right_ne_zero_of_mul hj)
    have hc : a.tag i * b.tag j = 1 := h.center i j (left_ne_zero_of_mul hj)
    rwa [hv] at hc
  · cases d
    · exact h.zero i j hn
    · change a.tag i * -b.tag j = 1
      rw [_root_.mul_neg,show a.tag i * b.tag j = -1 from h.one i j hn,neg_neg]

def blend (u : N → ℝ) (A : N → Matrix I J ℝ) := ∑ t, u t • A t

variable (u : N → ℝ) (A B : N → Matrix I J ℝ)

omit [Fintype I] [Fintype J] in
theorem blend_at (i : I) (j : J) : blend u A i j = ∑ t, u t * A t i j := by
  simp only [blend,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

omit [Fintype I] [Fintype J] in
theorem blend_add : blend u (fun t => A t + B t) = blend u A + blend u B := by
  simp only [blend,smul_add,Finset.sum_add_distrib]

omit [Fintype I] [Fintype J] in
theorem blend_sub : blend u (fun t => A t - B t) = blend u A - blend u B := by
  simp only [blend,smul_sub,Finset.sum_sub_distrib]

omit [Fintype I] [Fintype J] in
theorem blend_scale (r : ℝ) : blend u (fun t => r • A t) = r • blend u A := by
  simp only [blend,Finset.smul_sum,smul_comm (u _) r]

omit [Fintype I] [Fintype J] in
theorem blend_flip : blend u (fun t => (A t)ᵀ) = (blend u A)ᵀ := by
  ext; simp only [blend_at,Matrix.transpose_apply]

omit [Fintype I] [Fintype K] in
theorem blend_mul (P : Matrix J K ℝ) :
    blend u (fun t => A t * P) = blend u A * P := by
  simp only [blend,Matrix.sum_mul,Matrix.smul_mul]

omit [Fintype J] [Fintype K] in
theorem mul_blend (P : Matrix K I ℝ) :
    blend u (fun t => P * A t) = P * blend u A := by
  simp only [blend,Matrix.mul_sum,Matrix.mul_smul]

def coeffNorm (u : N → ℝ) := ∑ t, (u t)^2

theorem coeffNorm_nn : 0 ≤ coeffNorm u := sum_nonneg (fun _ _ => sq_nonneg _)

end
end Theory.KitaevCut.Inset.Ends.Line
