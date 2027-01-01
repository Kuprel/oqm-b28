import RiseBitsRadius
import CutFastN17

/-!
# Local signed overlap values on 17 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius17 : fits 17 0 (fun _ => packed17.Z) = true := by
  decide +kernel

theorem overlap17_0 : sample 17 0 (fun _ => packed17.X) 0 = 1005194 := by
  decide +kernel

theorem overlap17_1 : sample 17 0 (fun _ => packed17.X) 1 = 1162435 := by
  decide +kernel

theorem overlap17_2 : sample 17 0 (fun _ => packed17.X) 2 = 1341890 := by
  decide +kernel

theorem overlap17_3 : sample 17 0 (fun _ => packed17.X) 3 = 1475393 := by
  decide +kernel

theorem overlap17_4 : sample 17 0 (fun _ => packed17.X) 4 = 1579948 := by
  decide +kernel

theorem overlap17_5 : sample 17 0 (fun _ => packed17.X) 5 = 1659220 := by
  decide +kernel

theorem overlap17_6 : sample 17 0 (fun _ => packed17.X) 6 = 1716447 := by
  decide +kernel

theorem overlap17_7 : sample 17 0 (fun _ => packed17.X) 7 = 1753614 := by
  decide +kernel

theorem overlap17_8 : sample 17 0 (fun _ => packed17.X) 8 = 1771916 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
