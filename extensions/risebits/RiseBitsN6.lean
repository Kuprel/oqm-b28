import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 6 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius6 : fits 6 0 (fun _ => packed6.Z) = true := by
  decide +kernel

theorem overlap6_0 : sample 6 0 (fun _ => packed6.X) 0 = 792182 := by
  decide +kernel

theorem overlap6_1 : sample 6 0 (fun _ => packed6.X) 1 = 872591 := by
  decide +kernel

theorem overlap6_2 : sample 6 0 (fun _ => packed6.X) 2 = 950651 := by
  decide +kernel

theorem overlap6_3 : sample 6 0 (fun _ => packed6.X) 3 = 972516 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
