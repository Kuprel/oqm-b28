import InsetPlatePorts

/-!
# Reducing the open term at the root

Every summand in the open coefficient has at least one factor coming
from the original column or an appended letter. Those factors are
determined by the common triple.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Theory.KitaevCut.Inset.Ends.Line.SideData
open Matrix
noncomputable section
variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    {s : SideData I K H} {b : Basis J} {c : Triple I J} {X : Triple H J}

def facing (s : SideData I K H) (c : Triple I J) :=
  s.route.frontᵀ*(s.Y*c.x) + s.route.rearᵀ*(s.Tᵀ*c.x) -
  s.route.lowᵀ*(s.T*(s.coeff*c.x))

def atBit (s : SideData I K H) (c : Triple I J) (d k : Bool) :=
  (s.route.edge d)ᵀ * (signed s.base s.Y * c.z k)

def stripCost (s : SideData I K H) (c : Triple I J) (left : Bool) :=
  s.facing c - (2:ℝ) • (if left then s.atBit c false true + s.atBit c true false
    else s.atBit c true true)

variable [DecidableEq H] [DecidableEq J] {V : Matrix J J ℝ}

theorem Lift.facing_eq (h : s.Lift b c X) (hv : Vᵀ = V) :
    box s.interior V X.x = innerM (s.facing c * V) X.x := by
  rw [interior,Matrix.mul_sub,box_add_left,box_sub_left,
    ← box_sym (s.route.lowᵀ*s.T*s.route.rear) hv,
    transpose_mul,transpose_mul,transpose_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc s.route.lowᵀ s.T,← Matrix.mul_assoc s.T,
    ← Matrix.mul_assoc,box_extract,box_extract]
  simp only [box_linear,facing,Matrix.add_mul,Matrix.sub_mul,inner_sum,inner_diff,
    Matrix.mul_assoc,h.root]
  abel

omit [Fintype K] in
theorem Lift.bit_eq (h : s.Lift b c X) (V : Matrix J J ℝ) (d k : Bool) :
    box (s.sideBit d k) V X.x = innerM (s.atBit c d k * V) X.x := by
  rw [sideBit,box_extract,h.insert,atBit]

theorem Lift.raw_eq (h : s.Lift b c X) (hv : Vᵀ = V) (left : Bool) :
    box (s.main left) V X.x = innerM (s.stripCost c left * V) X.x := by
  rw [main,box_average _ hv,raw,box_sub_left,box_scalar_left,h.facing_eq hv]
  cases left <;> simp only [stripCost,localBits,Bool.false_eq_true,↓reduceIte,
    Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,inner_diff,inner_scale,inner_sum,
    box_add_left,h.bit_eq]

def vacDir (s : SideData I K H) (c : Triple I J) :=
  s.route.lowᵀ*(s.vac*c.x) -
    (s.route.ap false)ᵀ*(s.vac*c.z false) - (s.route.ap true)ᵀ*(s.vac*c.z true)

omit [Fintype K] in
theorem Lift.delta_eq (h : s.Lift b c X) (V : Matrix J J ℝ) :
    box (s.delta s.vac) V X.x = innerM (s.vacDir c * V) X.x := by
  simp only [delta,vacDir,box_sub_left,box_follow,h.root,h.insert,Matrix.sub_mul,inner_diff]

end
end Theory.KitaevCut.Inset.Ends.Line.SideData
