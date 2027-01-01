import RiseBitsTransfer
import RiseBitsN21
import RiseBitsN22

/-!
# The strict slope profile on cuts with 21 through 22 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem shape21 : Shape 21 := by
  refine from_blocks (k := 14) (c := 7) (V := grid21.Y) (R := grid21.J) (by decide) (by decide) scalar21 blocks21 radius21 ?_
  intro j hj
  change 2*j+1 < 21 at hj
  have top : j < 10 := by omega
  interval_cases j
  · rw [overlap21_0,overlap21_1]; decide
  · rw [overlap21_1,overlap21_2]; decide
  · rw [overlap21_2,overlap21_3]; decide
  · rw [overlap21_3,overlap21_4]; decide
  · rw [overlap21_4,overlap21_5]; decide
  · rw [overlap21_5,overlap21_6]; decide
  · rw [overlap21_6,overlap21_7]; decide
  · rw [overlap21_7,overlap21_8]; decide
  · rw [overlap21_8,overlap21_9]; decide
  · rw [overlap21_9,overlap21_10]; decide

theorem shape22 : Shape 22 := by
  refine from_blocks (k := 14) (c := 8) (V := grid22.Y) (R := grid22.J) (by decide) (by decide) scalar22 blocks22 radius22 ?_
  intro j hj
  change 2*j+1 < 22 at hj
  have top : j < 11 := by omega
  interval_cases j
  · rw [overlap22_0,overlap22_1]; decide
  · rw [overlap22_1,overlap22_2]; decide
  · rw [overlap22_2,overlap22_3]; decide
  · rw [overlap22_3,overlap22_4]; decide
  · rw [overlap22_4,overlap22_5]; decide
  · rw [overlap22_5,overlap22_6]; decide
  · rw [overlap22_6,overlap22_7]; decide
  · rw [overlap22_7,overlap22_8]; decide
  · rw [overlap22_8,overlap22_9]; decide
  · rw [overlap22_9,overlap22_10]; decide
  · rw [overlap22_10,overlap22_11]; decide

end
end Theory.KitaevCut.RiseBits
