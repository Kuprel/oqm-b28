import LaneNetwork
import LaneBinary11

/-!
# Strict increase at 11 bits with the simultaneous comparison
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

set_option maxHeartbeats 300000000

theorem run11B : network table11 = true := by decide +kernel

theorem growth11B : StrictMonoOn (fun x => x * signal x 11) (Icc (98/1000) (174/1000)) :=
  network_strict (by decide) run11B

end
end Theory.KitaevCut.Lane
