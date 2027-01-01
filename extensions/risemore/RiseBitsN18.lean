import RiseBitsRadius
import CutFastN18

/-!
# Local signed overlap values on 18 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius18 : fits 18 0 (fun _ => packed18.Z) = true := by
  decide +kernel

theorem overlap18_0 : sample 18 0 (fun _ => packed18.X) 0 = 1033102 := by
  decide +kernel

theorem overlap18_1 : sample 18 0 (fun _ => packed18.X) 1 = 1197057 := by
  decide +kernel

theorem overlap18_2 : sample 18 0 (fun _ => packed18.X) 2 = 1384765 := by
  decide +kernel

theorem overlap18_3 : sample 18 0 (fun _ => packed18.X) 3 = 1526062 := by
  decide +kernel

theorem overlap18_4 : sample 18 0 (fun _ => packed18.X) 4 = 1638264 := by
  decide +kernel

theorem overlap18_5 : sample 18 0 (fun _ => packed18.X) 5 = 1725132 := by
  decide +kernel

theorem overlap18_6 : sample 18 0 (fun _ => packed18.X) 6 = 1790022 := by
  decide +kernel

theorem overlap18_7 : sample 18 0 (fun _ => packed18.X) 7 = 1835050 := by
  decide +kernel

theorem overlap18_8 : sample 18 0 (fun _ => packed18.X) 8 = 1861566 := by
  decide +kernel

theorem overlap18_9 : sample 18 0 (fun _ => packed18.X) 9 = 1870324 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
