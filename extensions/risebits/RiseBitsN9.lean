import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 9 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius9 : fits 9 0 (fun _ => packed9.Z) = true := by
  decide +kernel

theorem overlap9_0 : sample 9 0 (fun _ => packed9.X) 0 = 827994 := by
  decide +kernel

theorem overlap9_1 : sample 9 0 (fun _ => packed9.X) 1 = 932548 := by
  decide +kernel

theorem overlap9_2 : sample 9 0 (fun _ => packed9.X) 2 = 1044834 := by
  decide +kernel

theorem overlap9_3 : sample 9 0 (fun _ => packed9.X) 3 = 1109457 := by
  decide +kernel

theorem overlap9_4 : sample 9 0 (fun _ => packed9.X) 4 = 1140944 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
