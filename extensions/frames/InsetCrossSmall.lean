import InsetCrossSlack

/-!
# Testing the overlap using only the two smaller bases

The stable large bases supply canonical solutions. No large inverse or
Gram matrix is required as numerical input to this test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Ends.Project
open Matrix Galerkin Transfer Finset
open scoped Kronecker MatrixOrder
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
variable [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
variable {m : Model I J} {k : Model X Y} {c : Row}
variable {P : Matrix I X ℝ} {N : Matrix J Y ℝ}

structure Small (k : Model X Y) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  left : k.data.a.Stable
  right : k.data.b.Stable
  tests : ∃ (t : k.Solves) (E : Matrix (k.Slot 1) (k.Slot 1) ℝ)
      (F : Matrix (k.Slot (-1)) (k.Slot (-1)) ℝ) (a : ℝ),
    0 < a ∧ E.PosDef ∧ (E - (k.sector t 1 + a • 1)).PosSemidef ∧
    (F - k.sector t (-1)).PosSemidef ∧
    (d^2 • E - pull (k.block t * E) F).PosSemidef

theorem Small.accepted (u : Small k c.d) (h : m.Valid c)
    (w : Expansion m k P N) : m.FiniteTest c.d := by
  classical
  obtain ⟨t,E,F,a,ha,he,hp,hq,hg⟩ := u.tests
  let d : m.Solves := canonical h.leftStable h.rightStable
  obtain ⟨z,hz,hs⟩ := slack (part m k P N 1) ha hp
  let p : Model.Projection m (k.Slot 1) (k.Slot (-1)) :=
    ⟨d,part m k P N 1,part m k P N (-1),k.block t,E,F,z⟩
  refine p.accepted h ⟨u.nonneg,hz,w.factor h u.right d t,he,?_,?_,hg⟩
  · rw [← part_gram w.left w.right h u.left u.right d t] at hs
    exact hs
  · rw [← part_gram w.left w.right h u.left u.right d t] at hq
    exact hq

end
end Theory.KitaevCut.Inset.Ends.Project
