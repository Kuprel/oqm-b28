import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 15 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius15 : fits 15 0 (fun _ => packed15.Z) = true := by
  decide +kernel

theorem overlap15_0 : sample 15 0 (fun _ => packed15.X) 0 = 952858 := by
  decide +kernel

theorem overlap15_1 : sample 15 0 (fun _ => packed15.X) 1 = 1096951 := by
  decide +kernel

theorem overlap15_2 : sample 15 0 (fun _ => packed15.X) 2 = 1260120 := by
  decide +kernel

theorem overlap15_3 : sample 15 0 (fun _ => packed15.X) 3 = 1377971 := by
  decide +kernel

theorem overlap15_4 : sample 15 0 (fun _ => packed15.X) 4 = 1466919 := by
  decide +kernel

theorem overlap15_5 : sample 15 0 (fun _ => packed15.X) 5 = 1530408 := by
  decide +kernel

theorem overlap15_6 : sample 15 0 (fun _ => packed15.X) 6 = 1571388 := by
  decide +kernel

theorem overlap15_7 : sample 15 0 (fun _ => packed15.X) 7 = 1591496 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
