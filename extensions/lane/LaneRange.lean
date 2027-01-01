import LaneSize8
import LaneSize9

/-!
# The independent coupling comparison on eight and nine free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem strict_range (hl : 8 ≤ n) (hu : n ≤ 9) :
    StrictMonoOn (fun x => x * signal x n) (Icc (98/1000) (174/1000)) := by
  interval_cases n
  · exact size8
  · exact size9

end
end Theory.KitaevCut.Lane
