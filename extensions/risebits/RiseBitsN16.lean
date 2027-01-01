import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 16 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius16 : fits 16 0 (fun _ => packed16.Z) = true := by
  decide +kernel

theorem overlap16_0 : sample 16 0 (fun _ => packed16.X) 0 = 978436 := by
  decide +kernel

theorem overlap16_1 : sample 16 0 (fun _ => packed16.X) 1 = 1129064 := by
  decide +kernel

theorem overlap16_2 : sample 16 0 (fun _ => packed16.X) 2 = 1300349 := by
  decide +kernel

theorem overlap16_3 : sample 16 0 (fun _ => packed16.X) 3 = 1426052 := by
  decide +kernel

theorem overlap16_4 : sample 16 0 (fun _ => packed16.X) 4 = 1522876 := by
  decide +kernel

theorem overlap16_5 : sample 16 0 (fun _ => packed16.X) 5 = 1594382 := by
  decide +kernel

theorem overlap16_6 : sample 16 0 (fun _ => packed16.X) 6 = 1643676 := by
  decide +kernel

theorem overlap16_7 : sample 16 0 (fun _ => packed16.X) 7 = 1672584 := by
  decide +kernel

theorem overlap16_8 : sample 16 0 (fun _ => packed16.X) 8 = 1682113 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
