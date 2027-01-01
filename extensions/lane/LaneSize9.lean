import LaneData9

/-!
# The signed growth comparison on 9 free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

set_option maxHeartbeats 300000000

theorem check9 : check table9 = true := by decide +kernel

theorem size9 : StrictMonoOn (fun x => x * signal x 9) (Icc (98/1000) (174/1000)) :=
  Lane.strict (by decide) check9

end
end Theory.KitaevCut.Lane
