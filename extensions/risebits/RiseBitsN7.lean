import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 7 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius7 : fits 7 0 (fun _ => packed7.Z) = true := by
  decide +kernel

theorem overlap7_0 : sample 7 0 (fun _ => packed7.X) 0 = 801151 := by
  decide +kernel

theorem overlap7_1 : sample 7 0 (fun _ => packed7.X) 1 = 890479 := by
  decide +kernel

theorem overlap7_2 : sample 7 0 (fun _ => packed7.X) 2 = 981595 := by
  decide +kernel

theorem overlap7_3 : sample 7 0 (fun _ => packed7.X) 3 = 1020710 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
