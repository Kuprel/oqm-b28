import CutElevenRows
import PackedCutCases

/-!
# Every signed cut through eleven free bits has a unique positive root
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

theorem columns11 {n : ℕ} (hn : n ≤ 11) : StrictTable n := by
  by_cases h : n ≤ 10
  · exact certificates h
  obtain rfl : n = 11 := by omega
  exact checked_table check11

theorem unique11 {n : ℕ} (hn : n ≤ 11) :
    ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 :=
  (columns11 hn).unique

end
end Theory.KitaevCut.PackedCut
