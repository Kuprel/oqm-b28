import RenewalCascade

/-!
# The driving terms of the five-block system

All constants here certify finiteness only. The small numerical
residual comes from the quadratic supersolution, independently of
their size.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {D : Type} {A : D → ℝ} {x y : D → E}

theorem Majorized.norm_apply (h : Majorized (fun z => ‖x z‖^2) A)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) :
    Majorized (fun z => ‖L (x z)‖^2) A := by
  let g := LinearMap.toContinuousLinearMap L
  apply (h.scale (sq_nonneg ‖g‖)).weaken
  intro z
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (g.le_opNorm (x z)) 2

theorem Majorized.eval (h : Majorized (fun z => ‖x z‖^2) A) (L : Column E) :
    Majorized (fun z => L (x z)^2) A := by
  simpa only [Real.norm_eq_abs,sq_abs] using h.norm_apply L

omit [FiniteDimensional ℝ E] in
theorem Majorized.times {f : D → ℝ} (h : Majorized (fun z => f z^2) A) (v : E) :
    Majorized (fun z => ‖f z • v‖^2) A := by
  apply (h.scale (sq_nonneg ‖v‖)).weaken
  intro z
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

omit [FiniteDimensional ℝ E] in
theorem Majorized.smul (h : Majorized (fun z => ‖x z‖^2) A) (s : ℝ) :
    Majorized (fun z => ‖s • x z‖^2) A := by
  apply (h.scale (sq_nonneg s)).weaken
  intro z
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Majorized.plus (h : Majorized (fun z => ‖x z‖^2) A)
    (g : Majorized (fun z => ‖y z‖^2) A) :
    Majorized (fun z => ‖x z + y z‖^2) A := by
  apply ((h.add g).scale (show (0:ℝ) ≤ 2 by norm_num)).weaken
  intro z
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x z) (y z)) 2
  linarith [sq_nonneg (‖x z‖-‖y z‖)]

theorem majorize_one {f : D → ℝ} (h : ∀ z, f z ≤ A z) : Majorized f A :=
  ⟨1,by norm_num,fun z => (h z).trans (by simp)⟩

namespace Slots

def groupA (z : Slots E) := ‖z.prefixRow‖^2 + ‖z.splitRow‖^2
def groupB (z : Slots E) := ‖z.nextRow‖^2 + z.delayX^2 + z.delayY^2
def groupC (z : Slots E) := ‖z.finalRow‖^2
def source (z : Slots E) := z.groupA+z.groupB

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem posA (z : Slots E) : 0 ≤ z.groupA := by unfold groupA; positivity
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem posB (z : Slots E) : 0 ≤ z.groupB := by unfold groupB; positivity
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem posC (z : Slots E) : 0 ≤ z.groupC := sq_nonneg _

end Slots

namespace Model
open Slots
variable (M : Model E) (e r : ℝ)

theorem delay_bound : Majorized (push (M.next e) r groupB) groupA := by
  have h : Majorized (fun z : Slots E => ‖z.prefixRow‖^2) groupA :=
    majorize_one fun _ => le_add_of_nonneg_right (sq_nonneg _)
  have g : Majorized (fun z : Slots E => ‖z.splitRow‖^2) groupA :=
    majorize_one fun _ => le_add_of_nonneg_left (sq_nonneg _)
  have hz := (h.norm_apply (M.T false)).smul e
  have ho := (h.norm_apply (M.T true)).smul (-(e+2))
  have hw := (g.norm_apply (M.T true)).eval M.b
  apply ((hz.add ((ho.add (g.eval M.b)).add hw)).scale (sq_nonneg r)).weaken
  intro z
  simp [next,groupB,push]

def injection (i : Bool) (z : Slots E) :=
  if i then
    M.T false z.nextRow + (-2*z.delayY) • M.a + e • (M.b z.splitRow • M.p - M.q z.splitRow • M.a)
  else M.T true z.nextRow + (-2*z.delayX) • M.a

omit [FiniteDimensional ℝ E] in
theorem injected (i : Bool) (z : Slots E) :
    (M.next e i z).finalRow = M.T i z.finalRow + M.injection e i z := by
  cases i <;> simp only [next,injection,ite_true,Bool.false_eq_true,ite_false] <;> abel

theorem injection_bound (i : Bool) :
    Majorized (fun z => ‖M.injection e i z‖^2) source := by
  have hn : Majorized (fun z : Slots E => ‖z.nextRow‖^2) source := by
    apply majorize_one; intro z
    unfold source groupB
    linarith [posA z,sq_nonneg z.delayX,sq_nonneg z.delayY]
  have hs : Majorized (fun z : Slots E => ‖z.splitRow‖^2) source := by
    apply majorize_one; intro z
    unfold source groupA
    linarith [posB z,sq_nonneg ‖z.prefixRow‖]
  have hx : Majorized (fun z : Slots E => z.delayX^2) source := by
    apply majorize_one; intro z
    unfold source groupB
    linarith [posA z,sq_nonneg ‖z.nextRow‖,sq_nonneg z.delayY]
  have hy : Majorized (fun z : Slots E => z.delayY^2) source := by
    apply majorize_one; intro z
    unfold source groupB
    linarith [posA z,sq_nonneg ‖z.nextRow‖,sq_nonneg z.delayX]
  cases i
  · simpa only [injection,Bool.false_eq_true,ite_false, smul_smul] using
      (hn.norm_apply (M.T true)).plus ((hx.times M.a).smul (-2))
  · have h := (((hs.eval M.b).times M.p).plus (((hs.eval M.q).times M.a).smul (-1))).smul e
    simp only [neg_one_smul] at h
    simpa only [injection,ite_true, smul_smul,sub_eq_add_neg] using
      ((hn.norm_apply (M.T false)).plus ((hy.times M.a).smul (-2))).plus h

end Model
end
end Theory.KitaevCut.Renewal.Machine
