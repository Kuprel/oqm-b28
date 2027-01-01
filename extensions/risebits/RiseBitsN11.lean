import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 11 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius11 : fits 11 0 (fun _ => packed11.Z) = true := by
  decide +kernel

theorem overlap11_0 : sample 11 0 (fun _ => packed11.X) 0 = 863445 := by
  decide +kernel

theorem overlap11_1 : sample 11 0 (fun _ => packed11.X) 1 = 981592 := by
  decide +kernel

theorem overlap11_2 : sample 11 0 (fun _ => packed11.X) 2 = 1111853 := by
  decide +kernel

theorem overlap11_3 : sample 11 0 (fun _ => packed11.X) 3 = 1196318 := by
  decide +kernel

theorem overlap11_4 : sample 11 0 (fun _ => packed11.X) 4 = 1250271 := by
  decide +kernel

theorem overlap11_5 : sample 11 0 (fun _ => packed11.X) 5 = 1276355 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
