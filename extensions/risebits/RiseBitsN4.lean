import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 4 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius4 : fits 4 0 (fun _ => packed4.Z) = true := by
  decide +kernel

theorem overlap4_0 : sample 4 0 (fun _ => packed4.X) 0 = 788377 := by
  decide +kernel

theorem overlap4_1 : sample 4 0 (fun _ => packed4.X) 1 = 844659 := by
  decide +kernel

theorem overlap4_2 : sample 4 0 (fun _ => packed4.X) 2 = 885314 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
