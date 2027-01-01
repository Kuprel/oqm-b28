import LaneTest12_0000
import LaneTest12_0001
import LaneTest12_0010
import LaneTest12_0011
import LaneTest12_0101
import LaneTest12_0110
import LaneTest12_0111
import LaneTest12_1010
import LaneTest12_1011
import LaneTest12_1111

/-!
# The sharp endpoint comparison at 12 bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

set_option maxHeartbeats 300000000

theorem compact12 : Compact table12 := by
  apply compact_of_small
  decide +kernel

theorem passes12 : Passes table12 (.full 12) (.full 12) := by
  have hy := compact12
  exact (triangle
    (triangle
      (square_passes (by decide) hy block12_0000)
      (square_passes (by decide) hy block12_0001)
      (square_passes (by decide) hy block12_0101))
    (glue
      (square_passes (by decide) hy block12_0010)
      (square_passes (by decide) hy block12_0011)
      (square_passes (by decide) hy block12_0110)
      (square_passes (by decide) hy block12_0111))
    (triangle
      (square_passes (by decide) hy block12_1010)
      (square_passes (by decide) hy block12_1011)
      (square_passes (by decide) hy block12_1111)))

theorem size12 : StrictMonoOn (fun x => x * signal x 12) (Icc (98/1000) (174/1000)) :=
  full_strict passes12

end
end Theory.KitaevCut.Lane
