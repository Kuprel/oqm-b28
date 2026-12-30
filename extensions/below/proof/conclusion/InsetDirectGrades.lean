import InsetDirectGap

/-!
# The metric preserves parity and the left filter reverses it
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Ends.Project Matrix Galerkin Transfer
noncomputable section

variable {I X : Type} [Fintype I] [Fintype X] {r : ℝ}
  {a : Basis I}
 

def Rule (a : Basis I) (A : Matrix I I ℝ) (d : ℝ) :=
  ∀ i j, A i j ≠ 0 → a.tag i * a.tag j = d

omit [Fintype I] [Fintype X] in
theorem shell_rule {n : ℕ} {s : Shell.Side} {t : Bool} (h : Vault.grading s n t) :
    Rule (s.basis n) (s.weighted n) (if t then -1 else 1) := by
  intro i j a
  rw [← h.rule i j a]
  cases h1 : s.odd i <;> cases h2 : s.odd j <;> simp [Shell.Side.basis,h1,h2]

theorem left_sym (hr : r ≠ 0) (p : I → Series) {A : Matrix I I ℝ} (ha : Aᵀ=A) :
    Transfer.Symmetric r (leftOp r p A).act := by
  apply symmetric_list hr (Equiv.prodComm I I)
  rintro ⟨i,j⟩
  have he : A i j = A j i := congrArg (fun B : Matrix I I ℝ => B j i) ha
  simp [leftPart,Part.swap,he]

theorem vacuum : Ends.Pure 1 empty := by simp [Ends.Pure]

theorem left_cut (hr : r ≠ 0) (ha : a.Valid) {A : Matrix I I ℝ} (g : Rule a A (-1)) :
    Exchanges (fun x => mask cutGate ((leftOp r (a.col true) A).act x)) := by
  intro j v hv h
  have h0 : v [] = 0 := by
    have e := congrFun h []
    rw [grade_nil,Pi.neg_apply] at e
    linarith
  have z : ∀ k, (leftPart (a.col true) A k).Flips := by
    rintro ⟨i,l⟩
    by_cases hh : A l i = 0
    · exact Or.inl hh
    · refine Or.inr ⟨_,_,_,_,ha.pure true l,vacuum,ha.pure true i,vacuum,?_⟩
      simpa [_root_.mul_comm] using g l i hh
  have m := exchanges_list hr z hv h
  change Step (mask cutGate ((leftOp r (a.col true) A).act v))
  rw [leftOp,act_sum,mask_open,mask_open]
  rw [act_sum,mask_cut h0] at m
  exact m

theorem metric_grade (hr : r ≠ 0) (ha : a.Valid) {A : Matrix I I ℝ} (g : Rule a A 1)
    {j : ℕ} {v : Series} (hv : Short j v) (ho : grade v = -v) :
    grade ((metric r (a.col false) A).act v) = -(metric r (a.col false) A).act v := by
  rw [metric,act_sum,mask_open,mask_open,grade_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i,l⟩ _
  by_cases hh : A l i = 0
  · simp [rightPart,Part.scaled,term,Term.act,hh]
  have hv' : Ends.Pure (-1) v := by simp [Ends.Pure,ho]
  have hs : Stops (depth j) v := hv
  have e := ((vacuum.weight r⁻¹).conv
    (((odd_ends hr vacuum (ha.pure false l) hs hv').masked openGate).conv
      ((ha.pure false i).weight r⁻¹))).scalar (A l i)
  unfold Ends.Pure at e
  rw [show (1:ℝ) * (-(1 * a.tag l) * a.tag i) = -1 by
    linarith only [g l i hh],neg_one_smul] at e
  exact e

end
end Theory.KitaevCut.Inset.Machine.Odd
