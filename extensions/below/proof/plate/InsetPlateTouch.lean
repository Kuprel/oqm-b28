import InsetPlateDirection

/-!
# Adjacent letters in the lifted coordinates

The sign is on the first factor. Moving the two fixed transitions
to the coefficient gives one term at each child of the left end.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J H K : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype K]

def marked (a : Basis I) (U : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => a.tag i * U i j

theorem inner_marked (a : Basis I) (A B : Matrix I J ℝ) :
    innerM A (marked a B) = innerM (marked a A) B := by
  simp only [innerM,marked,of_apply]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem inner_add (A B C : Matrix I J ℝ) :
    innerM A (B+C) = innerM A B + innerM A C := by
  rw [inner_comm,inner_sum,inner_comm A B,inner_comm A C]

namespace SideData
variable [DecidableEq J]

def children (s : SideData I K H) (b : Basis J) (M : Matrix I J ℝ) :=
  s.stripᵀ * ((2:ℝ) • (marked s.base M * b.trans true)) * b.ports.child false +
  s.stripᵀ * ((2:ℝ) • (marked s.base M * b.trans false)) * b.ports.child true

omit [Fintype K] in
theorem child_dir (s : SideData I K H) (b : Basis J) (M : Matrix I J ℝ)
    (X : Triple H J) (d c : Bool) :
    2 * innerM M (s.strip * X.z d * (b.trans c)ᵀ) =
      innerM (s.stripᵀ * ((2:ℝ) • (M * b.trans c)) * b.ports.child d) (X.spread b) := by
  rw [move_right (b.ports.child d),Triple.spread_child,Matrix.mul_smul,inner_scale,
    inner_right,transpose_transpose,inner_left]

omit [Fintype K] in
theorem children_eq (s : SideData I K H) (b : Basis J) (M : Matrix I J ℝ)
    (X : Triple H J) :
    2 * innerM M (s.touch b X.z) = innerM (s.children b M) (X.spread b) := by
  change 2 * innerM M (marked s.base (s.strip * X.z false * (b.trans true)ᵀ +
    s.strip * X.z true * (b.trans false)ᵀ)) = _
  rw [inner_marked,inner_add,_root_.mul_add,child_dir,child_dir,children,inner_sum]

variable [DecidableEq H] [DecidableEq K] {s : SideData I K H} {b : Basis J}
    {X : Triple H J}

theorem onto (s : SideData I K H) (b : Basis J) (h : X.Fit s.full b)
    (U V : Matrix J J ℝ) (x g : Matrix I J ℝ) (F : Matrix H J ℝ) :
    innerM (F*V) X.x + s.contact (mixedInverse s.aux b) U x X.x +
      s.fixed (mixedInverse s.aux b) x g X.x =
    innerM (s.gradient b U V x g F * b.ports.root) (X.spread b) + s.center b x g := by
  rw [s.combine,move_right b.ports.root,h.spread_root]

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
