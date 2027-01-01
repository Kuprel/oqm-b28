import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 8 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius8 : fits 8 0 (fun _ => packed8.Z) = true := by
  decide +kernel

theorem overlap8_0 : sample 8 0 (fun _ => packed8.X) 0 = 813300 := by
  decide +kernel

theorem overlap8_1 : sample 8 0 (fun _ => packed8.X) 1 = 910550 := by
  decide +kernel

theorem overlap8_2 : sample 8 0 (fun _ => packed8.X) 2 = 1012844 := by
  decide +kernel

theorem overlap8_3 : sample 8 0 (fun _ => packed8.X) 3 = 1065741 := by
  decide +kernel

theorem overlap8_4 : sample 8 0 (fun _ => packed8.X) 4 = 1083204 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
