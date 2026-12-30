import InsetShellIndex

/-!
# Interpreting integer comparisons as entrywise tolerances
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Machine.Shell.Data
open Ends Matrix Guard KitaevCheck
noncomputable section
variable {D : Data} {v : Minor.ListData} {a : ℤ} {i j : ℕ} {o : Bool}

theorem Valid.nearG (h : D.Valid v) (t : D.checkGram o a i j = true) :
    |Minor.scaled a 98 - (D.G (D.code o i) (D.code o j):ℝ) / D.gUnit -
      1/10^6 * (if i = j then 1 else 0)| ≤ 1/2^40 := by
  simp only [checkGram,decide_eq_true_eq] at t
  have g := (Int.cast_le (R := ℝ)).mpr t
  push_cast at g
  have u := h.gpos
  rw [abs_le] at g ⊢
  unfold Minor.scaled
  split at g <;> rename_i q
  · rw [ite_eq_left q]
    constructor <;> field_simp <;> linarith only [g]
  · rw [ite_eq_right q]
    constructor <;> field_simp <;> linarith only [g]

theorem Valid.nearK (h : D.Valid v) (t : D.checkBlock a i j = true) :
    |Minor.scaled (elem (D.correction i) j) 110 -
      (D.O (D.code true i) (D.code false j):ℝ) / ((D.unit:ℝ)*2^160) -
      Minor.scaled a 120| ≤ 1/2^115 := by
  simp only [checkBlock,decide_eq_true_eq] at t
  have g := (Int.cast_le (R := ℝ)).mpr t
  push_cast at g
  have u : 0 < (D.unit:ℝ) := by exact_mod_cast h.pos
  rw [abs_le] at g ⊢
  unfold Minor.scaled
  constructor <;> field_simp <;> linarith only [g]

theorem Valid.encodedX (h : D.Valid v) (i j : Minor.X) :
    D.checkGram false (Minor.rev 496 (v.e i) j) i j = true := by
  have z := h.approx i i.isLt
  simp only [roundRow,Bool.and_eq_true,every_eq] at z
  exact z.1 j j.isLt

theorem Valid.encodedY (h : D.Valid v) (i : Minor.Y) :
    (∀ j < 492, D.checkGram true (elem (v.f i) j) i j = true) ∧
    (∀ j < 496, D.checkBlock (elem (v.k i) j) i j = true) := by
  have z := h.approx i (lt_trans i.isLt (by decide : 492<496))
  simp only [roundRow,Bool.and_eq_true,ite_eq_left i.isLt,every_eq] at z
  exact z.2

end
end Theory.KitaevCut.Inset.Machine.Shell.Data
