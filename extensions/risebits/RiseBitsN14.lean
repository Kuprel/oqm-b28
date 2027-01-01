import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 14 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius14 : fits 14 0 (fun _ => packed14.Z) = true := by
  decide +kernel

theorem overlap14_0 : sample 14 0 (fun _ => packed14.X) 0 = 928501 := by
  decide +kernel

theorem overlap14_1 : sample 14 0 (fun _ => packed14.X) 1 = 1066113 := by
  decide +kernel

theorem overlap14_2 : sample 14 0 (fun _ => packed14.X) 2 = 1221180 := by
  decide +kernel

theorem overlap14_3 : sample 14 0 (fun _ => packed14.X) 3 = 1331070 := by
  decide +kernel

theorem overlap14_4 : sample 14 0 (fun _ => packed14.X) 4 = 1411919 := by
  decide +kernel

theorem overlap14_5 : sample 14 0 (fun _ => packed14.X) 5 = 1467033 := by
  decide +kernel

theorem overlap14_6 : sample 14 0 (fun _ => packed14.X) 6 = 1499175 := by
  decide +kernel

theorem overlap14_7 : sample 14 0 (fun _ => packed14.X) 7 = 1509742 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
