import RenewalMatchedProduct

/-!
# The split Gram matrix from three finite resolves

The radius weights in the covectors cancel. Two same-end systems
give the diagonal Gram vectors. A single mixed system handles the
two strict orders of a pair of splits.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J}

def finiteGram (L : Joint I J) (C : I × I → ℝ) (D : J × J → ℝ) : Joint I J :=
  Matrix.of fun s t => C ⬝ᵥ bothSource L D s t

theorem covector_entry {L : Joint I J} (ha : a.Stable) (hb : b.Stable)
    (hL : Resolves (mixedStep a b) L) {r : ℝ} (hr : r ≠ 0) (s t : I × J) :
    pair r (covector r (a.col true) (b.col false) s)
      (covector r (a.col true) (b.col false) t) =
    finiteGram L (pairedCol a) (pairedCol b) s t := by
  rw [← pair_coord,covector,covector,coord_cancel hr,coord_cancel hr,
    bothSides_contract ha hb s t]
  exact dual_eval (plain a) (pairedCol_step ha) (bothSides_step ha hb hL s t)

structure Resolutions (a : Basis I) (b : Basis J) where
  left : Joint I I
  right : Joint J J
  joint : Joint I J
  left_spec : Resolves (plain a) left
  right_spec : Resolves (plain b) right
  joint_spec : Resolves (mixedStep a b) joint

namespace Resolutions

def matrix (d : Resolutions a b) :=
  finiteGram d.joint (d.left *ᵥ seedPair a) (d.right *ᵥ seedPair b)

theorem exact_gram (d : Resolutions a b) (ha : a.Stable) (hb : b.Stable) {r : ℝ} (hr : r ≠ 0) :
    gram r (covector r (a.col true) (b.col false)) = d.matrix := by
  rw [matrix,← pairedCol_solution ha d.left_spec,← pairedCol_solution hb d.right_spec]
  ext s t
  exact covector_entry ha hb d.joint_spec hr s t

theorem exact_cross (d : Resolutions a b) (ha : a.Stable) (hb : b.Stable)
    (Y : Matrix I I ℝ) (U : Matrix J J ℝ) :
    crossing a b Y U = finiteCross d.joint Y U :=
  crossing_entry ha hb d.joint_spec Y U

end Resolutions

end
end Theory.KitaevCut.Renewal.Ends
