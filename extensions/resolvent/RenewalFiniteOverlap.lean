import RenewalMatchedGram

/-!
# Checking the entire overlap inequality with finite matrices

All entries in these hypotheses are given by finite sums and products
of the model matrices and the three supplied inverses.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Model
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m : Model I J} {c : Row} {r e : ℝ} {W V : Series}

abbrev Solves (m : Model I J) := Resolutions m.data.a m.data.b

def sector (m : Model I J) (d : m.Solves) (s : ℝ) : Matrix (m.Slot s) (m.Slot s) ℝ :=
  d.matrix.submatrix Subtype.val Subtype.val

def block (m : Model I J) (d : m.Solves) : Matrix (m.Slot (-1)) (m.Slot 1) ℝ :=
  (m.correction - finiteCross d.joint m.Y m.data.base).submatrix Subtype.val Subtype.val

structure FiniteTest (m : Model I J) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  matrices : ∃ (d : m.Solves) (E : Matrix (m.Slot 1) (m.Slot 1) ℝ)
    (F : Matrix (m.Slot (-1)) (m.Slot (-1)) ℝ),
    E.PosDef ∧ (E - m.sector d 1).PosSemidef ∧ (F - m.sector d (-1)).PosSemidef ∧
      (δ ^ 2 • E - pull (m.block d * E) F).PosSemidef

theorem Valid.sector_eq (h : m.Valid c) (d : m.Solves) (hr : r ≠ 0) (s : ℝ) :
    gram r (m.cols r s) = m.sector d s := by
  rw [sector,← d.exact_gram h.leftStable h.rightStable hr]
  rfl

theorem Valid.block_eq (h : m.Valid c) (d : m.Solves) : m.rectangular = m.block d := by
  rw [rectangular,overlap,d.exact_cross h.leftStable h.rightStable,block]

theorem Valid.tests (h : m.Valid c) (hr : r ≠ 0) (ht : m.FiniteTest c.d) :
    m.GramTests r c.d := by
  obtain ⟨d,E,F,he,hp,hq,hd⟩ := ht.matrices
  refine ⟨ht.nonneg,E,F,he,?_,?_,?_⟩
  · rw [Covers,h.sector_eq d hr]
    exact hp
  · rw [Covers,h.sector_eq d hr]
    exact hq
  · rw [h.block_eq d]
    exact hd

theorem Valid.by_matrices (h : m.Valid c) (hr : 1 < r) (ht : m.FiniteTest c.d)
    (hd : Tree.Difference e r c.K W V) (hs : m.Split e r c V) :
    AtRadius e r W c (m.action r) (m.right r) :=
  h.local_test hr (h.tests (by linarith) ht) hd hs

end
end Theory.KitaevCut.Renewal.Ends.Model
