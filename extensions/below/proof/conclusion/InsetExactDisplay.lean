import InsetExactOdd
import InsetRealDerivative

/-!
# Transferring a realized derivative to the exact pairing
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
namespace Theory.KitaevCut.Inset.Ends
open Matrix Galerkin Transfer Line
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {r : ℝ} {m : Model I J} {u v : Series} {n : ℕ}

variable {e : ℝ} {c : Row} {V : Series}

theorem Model.Complete.left_fast (hm : m.Complete) (hu : Stops n u) :
    Fast (m.leftValue u) := by
  apply Fast.finite_sum
  intro k
  exact (Fast.cat (hm.a.margin true _) (hu.peeling _ _).fast).scaled _

variable {K L D E : Type} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    [Fintype D] [Fintype E] {l : D → Substitution} {h : E → Substitution}

theorem Model.Complete.transfer (hm : m.Complete) (hr : r ≠ 0)
    (x : Realization false l m.data.b K) (y : Realization true h m.data.a L)
    (hd : m.Displays e r c V l h) (hu : Stops n u) (hs : Step u) :
    pair r ((m.action r).act u) (derivG e V u) -
    c.η * pair r ((m.action r).act u) ((m.left r).act u) =
    pair r ((m.action r).act u) (plus e u + (boundarySymbol r l h).act u) := by
  have hw := weighted_stop hu r
  have hg := (hw.plus e).fast.add (boundary_fast x.good y.good hw)
  rw [← pair_coord,← pair_coord r ((m.action r).act u) ((m.left r).act u),
    m.action_coord hu hs.empty hr,m.left_coord hu hr,hd hu hs,
    shift_cancel (tiles_fast hm.a hm.b hw _ _).cut hg (hm.left_fast hw),
    ← pair_coord r ((m.action r).act u) (plus e u + _),
    m.action_coord hu hs.empty hr,coord_add_two,coord_plus,boundary_output hu hr]

end
end Theory.KitaevCut.Inset.Ends
