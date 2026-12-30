import InsetPlateTouch

/-!
# Two ordinary quadratic forms and the common center

All occurrences of the two lifted triples are now accounted for by
positive quadratic terms and explicit linear coefficients.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 10000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

def loadTerm {I J : Type} [Fintype I] [Fintype J] (D : Matrix I I ℝ)
    (Q : Matrix J J ℝ) (G W : Matrix I J ℝ) := box D Q W + innerM G W

namespace Table
variable {I J K L H G : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype H] [Fintype G] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    [DecidableEq H] [DecidableEq G]

variable (p : Table I J K L H G) (c : Triple I J)

def corrected := effect p.C c.x

def smallPart :=
  p.s.center p.t.base c.x (p.corrected c) + p.t.center p.s.base c.xᵀ (p.corrected c)ᵀ -
    4 * box p.s.vac p.t.Y c.x

def frontCost :=
  p.s.gradient p.t.base p.t.Y p.V c.x (p.corrected c) (p.s.firstDir c p.Z p.β p.γ)

def backCost :=
  p.t.gradient p.s.base p.s.Y p.W c.xᵀ (p.corrected c)ᵀ (p.t.lastDir c.turn p.β)

def leftLoad :=
  p.frontCost c * p.t.base.ports.root +
    p.s.children p.t.base (p.s.Y*c.x*p.t.Yᵀ + p.corrected c)

def rightLoad := p.backCost c * p.s.base.ports.root

def leftCost := test p.t.base.ports p.t.Y p.V
def rightCost := p.β • test p.s.base.ports (p.s.Y+p.Z) p.W

variable {p c} {X : Triple H J} {R : Triple G I} {e : ℝ}

theorem Ready.decompose (hp : p.Ready e) (hv : p.Vᵀ = p.V) (hw : p.Wᵀ = p.W)
    (hx : p.s.Lift p.t.base c X) (hr : p.t.Lift p.s.base c.turn R) :
    p.wall c X R =
      p.smallPart c +
      loadTerm p.A p.leftCost (p.leftLoad c) (X.spread p.t.base) +
      loadTerm p.B p.rightCost (p.rightLoad c) (R.spread p.s.base) := by
  have hl := p.s.onto p.t.base hx.fit p.t.Y p.V c.x (p.corrected c) (p.s.firstDir c p.Z p.β p.γ)
  have hb := p.t.onto p.s.base hr.fit p.s.Y p.W c.xᵀ (p.corrected c)ᵀ (p.t.lastDir c.turn p.β)
  rw [wall,first,last,Triple.term_eq hx.fit,Triple.term_eq hr.fit,hx.first_dir hv,
    _root_.mul_add,hr.last_dir hw hp.beta.ne',seam,SideData.marginAt]
  dsimp only
  rw [SideData.children_eq,smallPart,loadTerm,loadTerm,leftLoad,rightLoad,frontCost,backCost,
    inner_sum,leftCost,rightCost,box_scalar_right]
  unfold corrected at *
  linarith only [hl,hb]

end Table
end
end Theory.KitaevCut.Inset.Ends.Line
