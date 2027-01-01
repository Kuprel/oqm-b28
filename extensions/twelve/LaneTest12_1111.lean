import LaneSquare
import LaneBinary12

/-!
# Upper triangular block 11 by 11 for 12 bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

set_option maxHeartbeats 3000000000

theorem block12_1111 : square table12 (Part.full 12).right.right (Part.full 12).right.right = true := by
  decide +kernel

end
end Theory.KitaevCut.Lane
