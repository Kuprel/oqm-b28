import InsetWaveEngine

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


open KitaevCheck
variable {a : Rotor} {n : ℕ}

structure Visible (a : Rotor) (n : ℕ) : Prop where
  card : n = choices a.left
  unit : 0 < a.s.unit
  valid : (a.s.basis n).Valid
  sight : a.sight = true

theorem r_pos (a : Rotor) : 0 < a.r.val := by
  have hu := a.upper
  have hd := a.lower
  simp only [r,val,Int.cast_natCast]
  positivity

theorem reci_val (a : Rotor) : a.reci.val = a.r.val⁻¹ := by
  simp [reci,r,val]

namespace Visible
variable (h : a.Visible n)
def v0 (h : a.Visible n) : Fin n :=
  ⟨vacuum a.left, by rw [h.card]; cases a.left <;> decide⟩
def v1 (h : a.Visible n) : Fin n :=
  ⟨single a.left, by rw [h.card]; cases a.left <;> decide⟩
def zs (h : a.Visible n) : Fin n :=
  ⟨strip a.left, by rw [h.card]; cases a.left <;> decide⟩
def zy (h : a.Visible n) : Fin n :=
  ⟨final a.left, by rw [h.card]; cases a.left <;> decide⟩

include h in
theorem initials : a.s.vacuum = vacuum a.left ∧ a.s.seed (single a.left) = 0 ∧
    a.s.seed (strip a.left) = 1 ∧ a.s.seed (final a.left) = 0 := by
  have e := h.sight
  simp only [Rotor.sight,Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨e.1.1.1.1,e.1.1.1.2,e.1.1.2,e.1.2⟩

include h in
theorem cells (i : Fin n) :
    a.s.trans false (single a.left) i = 0 ∧
    a.s.trans true (single a.left) i =
      (if i.val = vacuum a.left then (a.s.unit:ℤ) else 0) ∧
    a.s.trans false (strip a.left) i * a.num =
      (if i.val = strip a.left then ((a.s.unit*a.den:ℕ):ℤ) else 0) ∧
    a.s.trans true (strip a.left) i = 0 ∧
    a.s.trans false (final a.left) i = 0 ∧
    a.s.trans true (final a.left) i =
      (if i.val = strip a.left then (a.s.unit:ℤ) else 0) := by
  have e := h.sight
  simp only [Rotor.sight,Bool.and_eq_true,every_eq] at e
  have t := e.2 i (h.card ▸ i.isLt)
  simp only [look,Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨t.1.1.1.1.1,t.1.1.1.1.2,t.1.1.1.2,t.1.1.2,t.1.2,t.2⟩

theorem empty_col : (a.s.basis n).col true h.v0 = empty := by
  have e := congrFun (h.valid.read_col true) ()
  change (∑ i : Fin n, (if i.val = a.s.vacuum then (1:ℝ) else 0) •
    (a.s.basis n).col true i) = empty at e
  rw [h.initials.1] at e
  change (∑ i : Fin n, (if i.val = h.v0.val then (1:ℝ) else 0) •
    (a.s.basis n).col true i) = empty at e
  simpa [← Fin.ext_iff,ite_smul] using e

theorem step_strip (i : Fin n) :
    (a.s.basis n).trans false h.zs i = if i = h.zs then a.r.val⁻¹ else 0 := by
  have u : (a.s.unit:ℝ) ≠ 0 := by exact_mod_cast h.unit.ne'
  have v : (a.num:ℝ) ≠ 0 := by exact_mod_cast a.upper.ne'
  have t := (h.cells i).2.2.1
  change a.s.trans false h.zs i * a.num =
    (if i.val = h.zs.val then ((a.s.unit*a.den:ℕ):ℤ) else 0) at t
  simp only [← Fin.ext_iff] at t
  change (a.s.trans false h.zs i:ℝ)/a.s.unit = _
  split <;> rename_i hi <;> simp only [hi,ite_true,ite_false] at t
  · simp only [r,val,Int.cast_natCast,inv_div]
    rw [div_eq_div_iff u v,mul_comm (a.den:ℝ)]
    subst i
    exact_mod_cast t
  · have eq : (a.s.trans false h.zs i:ℝ)*a.num = 0 := by exact_mod_cast t
    rw [(mul_eq_zero.mp eq).resolve_right v]
    simp
end Visible

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
