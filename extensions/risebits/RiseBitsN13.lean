import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 13 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius13 : fits 13 0 (fun _ => packed13.Z) = true := by
  decide +kernel

theorem overlap13_0 : sample 13 0 (fun _ => packed13.X) 0 = 905421 := by
  decide +kernel

theorem overlap13_1 : sample 13 0 (fun _ => packed13.X) 1 = 1036577 := by
  decide +kernel

theorem overlap13_2 : sample 13 0 (fun _ => packed13.X) 2 = 1183507 := by
  decide +kernel

theorem overlap13_3 : sample 13 0 (fun _ => packed13.X) 3 = 1285252 := by
  decide +kernel

theorem overlap13_4 : sample 13 0 (fun _ => packed13.X) 4 = 1357673 := by
  decide +kernel

theorem overlap13_5 : sample 13 0 (fun _ => packed13.X) 5 = 1403910 := by
  decide +kernel

theorem overlap13_6 : sample 13 0 (fun _ => packed13.X) 6 = 1426490 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
