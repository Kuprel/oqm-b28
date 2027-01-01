import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 12 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius12 : fits 12 0 (fun _ => packed12.Z) = true := by
  decide +kernel

theorem overlap12_0 : sample 12 0 (fun _ => packed12.X) 0 = 883700 := by
  decide +kernel

theorem overlap12_1 : sample 12 0 (fun _ => packed12.X) 1 = 1008385 := by
  decide +kernel

theorem overlap12_2 : sample 12 0 (fun _ => packed12.X) 2 = 1147075 := by
  decide +kernel

theorem overlap12_3 : sample 12 0 (fun _ => packed12.X) 3 = 1240391 := by
  decide +kernel

theorem overlap12_4 : sample 12 0 (fun _ => packed12.X) 4 = 1303913 := by
  decide +kernel

theorem overlap12_5 : sample 12 0 (fun _ => packed12.X) 5 = 1340570 := by
  decide +kernel

theorem overlap12_6 : sample 12 0 (fun _ => packed12.X) 6 = 1352578 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
