import LaneRead

/-!
# The candidate for 12 free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

set_option maxHeartbeats 3000000000

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  readRows (source.parent.getD "." / "rows12.bin") 12 `Theory.KitaevCut.Lane.table12

end
end Theory.KitaevCut.Lane
