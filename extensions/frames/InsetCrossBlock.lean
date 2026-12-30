import InsetCrossLift

/-!
# Certifying the overlap on the multiplier coordinates

Only the input Gram bound needs slack. The two projected Grams and
the block identity are finite matrix expressions.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Ends.Model
open Matrix Galerkin Transfer
open scoped MatrixOrder
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
variable [DecidableEq I] [DecidableEq J] {m : Model I J} {c : Row}

theorem Valid.sector_pos (h : m.Valid c) (a : m.Solves) (s : ℝ) :
    (m.sector a s).PosSemidef := by
  rw [← h.sector_eq a (show (1:ℝ) ≠ 0 by norm_num)]
  apply Project.gram_psd (by norm_num)
  intro i
  exact covector_weight (h.leftStable.margin true) (h.rightStable.margin false) (by norm_num) i.val

structure Projection (m : Model I J) (X Y : Type) [Fintype X] [Fintype Y] where
  a : m.Solves
  input : Matrix (m.Slot 1) X ℝ
  output : Matrix (m.Slot (-1)) Y ℝ
  small : Matrix Y X ℝ
  source : Matrix X X ℝ
  target : Matrix Y Y ℝ
  margin : ℝ

namespace Projection
variable (p : Projection m X Y)

def A : Matrix X X ℝ := pull p.input (m.sector p.a 1)
def B : Matrix Y Y ℝ := pull p.output (m.sector p.a (-1))

structure Test (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  slack : 0 < p.margin
  factor : m.block p.a = p.output * p.small * p.inputᵀ
  invertible : p.source.PosDef
  before : (p.source - (p.A + p.margin • (p.inputᵀ * p.input))).PosSemidef
  after : (p.target - p.B).PosSemidef
  gain : (d^2 • p.source - pull (p.small * p.source) p.target).PosSemidef

theorem accepted (h : m.Valid c) (hp : p.Test c.d) : m.FiniteTest c.d := by
  classical
  let E := m.sector p.a 1 + p.margin • (1 : Matrix (m.Slot 1) (m.Slot 1) ℝ)
  have e : E.PosDef := by
    unfold E
    rw [add_comm]
    exact (Matrix.PosDef.one.smul hp.slack).add_posSemidef (h.sector_pos p.a 1)
  have a : (p.source - pull p.input E).PosSemidef := by
    simpa only [E,A,pull,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one] using hp.before
  refine ⟨hp.nonneg,p.a,E,m.sector p.a (-1),e,?_,?_,?_⟩
  · simpa only [E,add_sub_cancel_left] using
      (show (p.margin • (1 : Matrix (m.Slot 1) (m.Slot 1) ℝ)).PosSemidef from
        (Matrix.PosDef.one.smul hp.slack).posSemidef)
  · rw [sub_self]
    exact Matrix.PosSemidef.zero
  · rw [hp.factor]
    exact Project.lift e.posSemidef hp.invertible a hp.after hp.gain

end Projection
end
end Theory.KitaevCut.Inset.Ends.Model
