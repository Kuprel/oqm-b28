import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 10 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius10 : fits 10 0 (fun _ => packed10.Z) = true := by
  decide +kernel

theorem overlap10_0 : sample 10 0 (fun _ => packed10.X) 0 = 844807 := by
  decide +kernel

theorem overlap10_1 : sample 10 0 (fun _ => packed10.X) 1 = 956277 := by
  decide +kernel

theorem overlap10_2 : sample 10 0 (fun _ => packed10.X) 2 = 1077796 := by
  decide +kernel

theorem overlap10_3 : sample 10 0 (fun _ => packed10.X) 3 = 1152793 := by
  decide +kernel

theorem overlap10_4 : sample 10 0 (fun _ => packed10.X) 4 = 1196215 := by
  decide +kernel

theorem overlap10_5 : sample 10 0 (fun _ => packed10.X) 5 = 1210302 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
