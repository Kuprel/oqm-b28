import RiseBitsTransfer
import RiseBitsN23

/-!
# The strict slope profile on cuts with 23 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem shape23 : Shape 23 := by
  refine from_blocks (k := 14) (c := 9) (V := grid23.Y) (R := grid23.J) (by decide) (by decide) scalar23 blocks23 radius23 ?_
  intro j hj
  change 2*j+1 < 23 at hj
  have top : j < 11 := by omega
  interval_cases j
  · rw [overlap23_0,overlap23_1]; decide
  · rw [overlap23_1,overlap23_2]; decide
  · rw [overlap23_2,overlap23_3]; decide
  · rw [overlap23_3,overlap23_4]; decide
  · rw [overlap23_4,overlap23_5]; decide
  · rw [overlap23_5,overlap23_6]; decide
  · rw [overlap23_6,overlap23_7]; decide
  · rw [overlap23_7,overlap23_8]; decide
  · rw [overlap23_8,overlap23_9]; decide
  · rw [overlap23_9,overlap23_10]; decide
  · rw [overlap23_10,overlap23_11]; decide

end
end Theory.KitaevCut.RiseBits
