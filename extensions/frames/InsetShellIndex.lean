import InsetShellEvaluation

/-!
# Enumerating the even and odd slots
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Machine.Shell.Data
open Ends Matrix Guard KitaevCheck
noncomputable section
variable {D : Data} {v : Minor.ListData}

def parity (o : Bool) : ℝ := if o then -1 else 1

def point (D : Data) (o : Bool) (k : ℕ) : I × J :=
  (⟨(D.code o k).1,Nat.mod_lt _ (by decide)⟩,⟨(D.code o k).2,Nat.mod_lt _ (by decide)⟩)

theorem parity_test (o : Bool) (x : I × J) :
    D.model.retained (parity o) x ↔ D.sign x.1 x.2 = o := by
  change (if D.left.odd x.1 then (-1:ℝ) else 1) * (if D.right.odd x.2 then -1 else 1) =
    parity o ↔ xor (D.left.odd x.1) (D.right.odd x.2) = o
  cases o <;> cases D.left.odd x.1 <;> cases D.right.odd x.2 <;> norm_num [parity]

theorem Valid.back (h : D.Valid v) (x : I × J) :
    D.index x.1 x.2 < extent (D.sign x.1 x.2) ∧
    D.code (D.sign x.1 x.2) (D.index x.1 x.2) = (x.1.val,x.2.val) := by
  have a := h.codes
  simp only [testCodes,Bool.and_eq_true,every_eq] at a
  simpa only [decodes,Bool.and_eq_true,decide_eq_true_eq] using
    a.1.1 x.1 x.1.isLt x.2 x.2.isLt

theorem Valid.front (h : D.Valid v) (o : Bool) (k : Fin (extent o)) :
    D.index (D.point o k).1 (D.point o k).2 = k.val ∧
    D.sign (D.point o k).1 (D.point o k).2 = o := by
  have a := h.codes
  simp only [testCodes,Bool.and_eq_true,every_eq] at a
  cases o
  · simpa only [point,encodes,Bool.and_eq_true,decide_eq_true_eq] using a.1.2 k k.isLt
  · simpa only [point,encodes,Bool.and_eq_true,decide_eq_true_eq] using a.2 k k.isLt

def Valid.labels (h : D.Valid v) (o : Bool) : Fin (extent o) ≃ D.model.Slot (parity o) where
  toFun k := ⟨D.point o k,(parity_test _ _).mpr (h.front o k).2⟩
  invFun x := ⟨D.index x.val.1 x.val.2,by
    have b := (h.back x.val).1
    rw [(parity_test o _).mp x.property] at b
    exact b⟩
  left_inv k := Fin.ext (h.front o k).1
  right_inv x := by
    have b := (h.back x.val).2
    rw [(parity_test o _).mp x.property] at b
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst b)) (Fin.ext (congrArg Prod.snd b)))

def Valid.source (h : D.Valid v) : Minor.X ≃ D.model.Slot 1 := h.labels false
def Valid.target (h : D.Valid v) : Minor.Y ≃ D.model.Slot (-1) := h.labels true

theorem Valid.crossing (h : D.Valid v) (i : Minor.Y) (j : Minor.X) :
    D.model.correction (h.target i).val (h.source j).val =
      Minor.scaled (elem (D.correction i) j) 110 := by
  change D.corr (D.point true i) (D.point false j) = _
  simp only [corr,(h.front true i).1,(h.front true i).2,(h.front false j).1,(h.front false j).2]
  rfl

end
end Theory.KitaevCut.Inset.Machine.Shell.Data
