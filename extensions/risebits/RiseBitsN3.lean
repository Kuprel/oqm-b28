import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 3 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius3 : fits 3 0 (fun _ => packed3.Z) = true := by
  decide +kernel

theorem overlap3_0 : sample 3 0 (fun _ => packed3.X) 0 = 797937 := by
  decide +kernel

theorem overlap3_1 : sample 3 0 (fun _ => packed3.X) 1 = 836189 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
