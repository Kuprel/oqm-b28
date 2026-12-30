import InsetWaveView
import InsetWaveRead

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


variable {a : Rotor} {n : ℕ}

theorem zeroStrip_grow (r : ℝ) (w : Word) (d : Bool) :
    zeroStrip r (w ++ [d]) = if d then 0 else r⁻¹ * zeroStrip r w := by
  induction w with
  | nil => cases d <;> simp [zeroStrip]
  | cons t w ih => cases t <;> cases d <;> simp [zeroStrip,ih]

theorem base_nil (a : Rotor) (i : Fin n) :
    (a.s.basis n).col true i [] = (a.s.seed i:ℝ) := rfl

theorem base_append (a : Rotor) (i : Fin n) (w : Word) (d : Bool) :
    (a.s.basis n).col true i (w ++ [d]) =
      ∑ j, (a.s.basis n).trans d i j * (a.s.basis n).col true j w :=
  col_grow _ true _ _ _

namespace Visible
variable (h : a.Visible n)

include h in
theorem unit_read (i j : Fin n)
    (he : ∀ k : Fin n, a.s.trans true i k = (if k.val = j.val then (a.s.unit:ℤ) else 0))
    (w : Word) :
    (a.s.basis n).col true i (w ++ [true]) = (a.s.basis n).col true j w := by
  have u : (a.s.unit:ℝ) ≠ 0 := by exact_mod_cast h.unit.ne'
  have step (k : Fin n) : (a.s.basis n).trans true i k = (if k = j then (1:ℝ) else 0) := by
    change (a.s.trans true i k:ℝ)/a.s.unit = _
    rw [he]
    simp [← Fin.ext_iff,ite_div,u]
  rw [base_append]
  simp [step,ite_mul]

theorem null_read (i : Fin n) (d : Bool) (he : ∀ k : Fin n, a.s.trans d i k = 0)
    (w : Word) :
    (a.s.basis n).col true i (w ++ [d]) = 0 := by
  rw [base_append]
  simp [Shell.Side.basis,he]

theorem single_col : (a.s.basis n).col true h.v1 = y := by
  funext w
  induction w using List.reverseRecOn with
  | nil => rw [base_nil]; change (a.s.seed (single a.left):ℝ) = _;simp [h.initials.2.1]
  | append_singleton w d _ =>
    have t : y = empty ⋆ᵣ put true empty := by simp [y]
    rw [t,append_bit]
    cases d
    · exact null_read _ _ (fun k => (h.cells k).1) _
    · rw [h.unit_read h.v1 h.v0 (fun k => (h.cells k).2.1),h.empty_col];rfl

theorem strip_col : (a.s.basis n).col true h.zs = zeroStrip a.r.val := by
  funext w
  induction w using List.reverseRecOn with
  | nil =>
    change (a.s.seed (strip a.left):ℝ) = 1
    simp [h.initials.2.2.1]
  | append_singleton w d ih =>
    rw [zeroStrip_grow]
    cases d
    · rw [base_append]
      simp [h.step_strip,ite_mul,ih]
    · exact null_read _ _ (fun k => (h.cells k).2.2.2.1) _

theorem final_col : (a.s.basis n).col true h.zy = zeroStrip a.r.val ⋆ᵣ y := by
  funext w
  induction w using List.reverseRecOn with
  | nil => rw [base_nil];change (a.s.seed (final a.left):ℝ) = _;simp [h.initials.2.2.2]
  | append_singleton w d _ =>
    rw [y,append_bit]
    cases d
    · exact null_read _ _ (fun k => (h.cells k).2.2.2.2.1) _
    · rw [h.unit_read h.zy h.zs (fun k => (h.cells k).2.2.2.2.2),h.strip_col];rfl
end Visible

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
