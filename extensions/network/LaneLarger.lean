import LaneNetwork10B
import LaneNetwork11B

/-!
# Independent coupling comparisons with ten and eleven free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem strict_larger (hl : 10 ≤ n) (hu : n ≤ 11) :
    StrictMonoOn (fun x => x * signal x n) (Icc (98/1000) (174/1000)) := by
  interval_cases n
  · exact growth10B
  · exact growth11B

end
end Theory.KitaevCut.Lane
