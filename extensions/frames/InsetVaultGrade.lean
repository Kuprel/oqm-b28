import InsetVaultMatrix
import InsetMiddleCancellation
import InsetShellApply

/-!
# Grade and vacuum checks on the short lists

The two weights are symmetric. Only the left weight reverses parity.
The correction reverses joint parity by its definition on two sectors.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevCut.Inset.Machine.Vault
open Guard Shell Ends Matrix KitaevCheck Galerkin Transfer
noncomputable section

variable {n : ℕ} {s : Shell.Side} {t : Bool}

def grading (s : Shell.Side) (n : ℕ) (t : Bool) : Prop :=
  s.vacuum < n ∧ s.seed s.vacuum = 1 ∧
  ∀ i < n, (s.odd i = false ∨ s.seed i = 0) ∧
    s.trans false s.vacuum i = 0 ∧ s.trans true s.vacuum i = 0 ∧
    ∀ j < n, (s.odd i = s.odd j ∨ s.trans false i j = 0) ∧
      (s.odd i ≠ s.odd j ∨ s.trans true i j = 0) ∧ s.weight i j = s.weight j i ∧
      (xor (s.odd i) (s.odd j) = t ∨ s.weight i j = 0)

def grades (s : Shell.Side) (n : ℕ) (t : Bool) :=
  decide (s.vacuum < n) && decide (s.seed s.vacuum = 1) &&
  every (fun i => decide (s.odd i = false ∨ s.seed i = 0) &&
    decide (s.trans false s.vacuum i = 0) && decide (s.trans true s.vacuum i = 0) &&
    every (fun j => decide (s.odd i = s.odd j ∨ s.trans false i j = 0) &&
      decide (s.odd i ≠ s.odd j ∨ s.trans true i j = 0) && decide (s.weight i j = s.weight j i) &&
      decide (xor (s.odd i) (s.odd j) = t ∨ s.weight i j = 0)) n) n

theorem grading_of_grades (h : grades s n t) : grading s n t := by
  simpa only [grades,Bool.and_eq_true,every_eq,decide_eq_true_eq,and_assoc,grading] using h

theorem grading.pick (h : grading s n t) {X : Type} (A : Matrix (Fin n) X ℝ)
    (w : Unit) (x : X) :
    ((s.basis n).read * A) w x = A ⟨s.vacuum,h.1⟩ x := by
  let v : Fin n := ⟨s.vacuum,h.1⟩
  have eq (j : Fin n) : j.val = s.vacuum ↔ j=v := ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
  simp [Matrix.mul_apply,Side.basis,eq,v]

theorem grading.valid (h : grading s n t) : (s.basis n).Valid := by
  constructor
  · ext i j
    rw [h.pick]
    simp [Side.basis,h.2.1]
  · intro c
    ext i j
    rw [h.pick]
    have e := h.2.2 _ j.isLt
    cases c <;> simp [Side.basis,e.2.1,e.2.2.1]
  · intro i
    rcases (h.2.2 _ i.isLt).1 with a|a <;> simp [Side.basis,a]
  · intro c i j
    have e := (h.2.2 _ i.isLt).2.2.2 _ j.isLt
    cases c with
    | false =>
      rcases e.1 with a|a <;> simp [Side.basis,a,sign]
    | true =>
      rcases e.2.1 with a|a
      · cases u : s.odd i <;> cases v : s.odd j <;> simp_all [Side.basis,sign]
      · simp [Side.basis,a]

theorem grading.sym (h : grading s n t) : (s.weighted n)ᵀ = s.weighted n := by
  ext i j
  have e := (h.2.2 _ i.isLt).2.2.2 _ j.isLt
  simp only [transpose_apply,Shell.Side.weighted,of_apply,e.2.2.1]

theorem grading.rule (h : grading s n t) (i j : Fin n) (a : s.weighted n i j ≠ 0) :
    xor (s.odd i) (s.odd j) = t := by
  apply ((h.2.2 _ i.isLt).2.2.2 _ j.isLt).2.2.2.resolve_right
  intro e
  simp [Shell.Side.weighted,e] at a

variable {D : Shell.Data}

theorem corr_sym (D : Shell.Data) : D.model.correctionᵀ = D.model.correction := by
  ext x y
  change D.corr y x = D.corr x y
  unfold Shell.Data.corr
  cases e : D.sign x.1 x.2 <;> cases f : D.sign y.1 y.2 <;> simp

theorem corr_off (D : Shell.Data) : switch D.a.tag D.b.tag D.model.correction := by
  intro x y h
  have a : D.sign x.1 x.2 ≠ D.sign y.1 y.2 := by
    intro e
    exact h (show D.corr x y = 0 by simp only [Shell.Data.corr,e,ite_true])
  change (if D.left.odd y.1 then (-1:ℝ) else 1) *
    (if D.right.odd y.2 then -1 else 1) * (if D.left.odd x.1 then -1 else 1) *
    (if D.right.odd x.2 then -1 else 1) = -1
  unfold Shell.Data.sign at a
  revert a
  cases D.left.odd x.1 <;> cases D.left.odd y.1 <;>
    cases D.right.odd x.2 <;> cases D.right.odd y.2 <;> norm_num

theorem terms_opposite (l : grading D.left 26 true) :
    opposite D.a.tag (tensors D.model.Y D.model.data.base) := by
  intro x y h
  change D.left.weighted 26 x.1 y.1 * D.right.weighted 38 x.2 y.2 ≠ 0 at h
  have a := l.rule x.1 y.1 (left_ne_zero_of_mul h)
  change (if D.left.odd x.1 then (-1:ℝ) else 1) + (if D.left.odd y.1 then -1 else 1) = 0
  revert a
  cases D.left.odd x.1 <;> cases D.left.odd y.1 <;> norm_num

theorem terms_switch (l : grading D.left 26 true) (r : grading D.right 38 false) :
    switch D.a.tag D.b.tag (tensors D.model.Y D.model.data.base) := by
  intro x y h
  change D.left.weighted 26 x.1 y.1 * D.right.weighted 38 x.2 y.2 ≠ 0 at h
  have a := l.rule x.1 y.1 (left_ne_zero_of_mul h)
  have b := r.rule x.2 y.2 (right_ne_zero_of_mul h)
  change (if D.left.odd y.1 then (-1:ℝ) else 1) *
    (if D.right.odd y.2 then -1 else 1) * (if D.left.odd x.1 then -1 else 1) *
    (if D.right.odd x.2 then -1 else 1) = -1
  revert a b
  cases D.left.odd x.1 <;> cases D.left.odd y.1 <;>
    cases D.right.odd x.2 <;> cases D.right.odd y.2 <;> norm_num

end
end Theory.KitaevCut.Inset.Machine.Vault
