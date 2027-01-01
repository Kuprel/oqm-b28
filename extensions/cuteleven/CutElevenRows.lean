import CutElevenParts
import CutElevenData

/-!
# Checking the polynomial column on 11 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 3000000000

noncomputable def test11 : Cube 11 → Bool := rowCheck 11 2048 5872 5858 case11.p case11.w

theorem block11_0 : every 6 (fun x => test11 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_1 : every 6 (fun x => test11 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_2 : every 6 (fun x => test11 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_3 : every 6 (fun x => test11 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_4 : every 6 (fun x => test11 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_5 : every 6 (fun x => test11 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_6 : every 6 (fun x => test11 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_7 : every 6 (fun x => test11 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_8 : every 6 (fun x => test11 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_9 : every 6 (fun x => test11 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_10 : every 6 (fun x => test11 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_11 : every 6 (fun x => test11 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_12 : every 6 (fun x => test11 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_13 : every 6 (fun x => test11 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_14 : every 6 (fun x => test11 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_15 : every 6 (fun x => test11 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_16 : every 6 (fun x => test11 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_17 : every 6 (fun x => test11 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_18 : every 6 (fun x => test11 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_19 : every 6 (fun x => test11 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_20 : every 6 (fun x => test11 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_21 : every 6 (fun x => test11 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_22 : every 6 (fun x => test11 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_23 : every 6 (fun x => test11 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_24 : every 6 (fun x => test11 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_25 : every 6 (fun x => test11 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_26 : every 6 (fun x => test11 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_27 : every 6 (fun x => test11 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_28 : every 6 (fun x => test11 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_29 : every 6 (fun x => test11 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr x)))))) = true := by
  decide +kernel

theorem block11_30 : every 6 (fun x => test11 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) = true := by
  decide +kernel

theorem block11_31 : every 6 (fun x => test11 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))))) = true := by
  decide +kernel

theorem full11 : every 11 test11 = true := by
  apply branches (n := 10)
  all_goals apply branches (n := 9)
  all_goals apply branches (n := 8)
  all_goals apply branches (n := 7)
  all_goals apply branches (n := 6)
  · exact block11_0
  · exact block11_1
  · exact block11_2
  · exact block11_3
  · exact block11_4
  · exact block11_5
  · exact block11_6
  · exact block11_7
  · exact block11_8
  · exact block11_9
  · exact block11_10
  · exact block11_11
  · exact block11_12
  · exact block11_13
  · exact block11_14
  · exact block11_15
  · exact block11_16
  · exact block11_17
  · exact block11_18
  · exact block11_19
  · exact block11_20
  · exact block11_21
  · exact block11_22
  · exact block11_23
  · exact block11_24
  · exact block11_25
  · exact block11_26
  · exact block11_27
  · exact block11_28
  · exact block11_29
  · exact block11_30
  · exact block11_31

theorem scalar11 : scalarCheck 11 2048 5872 5858 case11.p case11.q = true := by
  decide +kernel

theorem sum11 : sigma 11 (bias 5872 5858 2048 case11.w) = signed 5872 5858 2049 case11.q := by
  decide +kernel

theorem check11 : checked 11 2048 5872 5858 case11.p case11.q case11.w = true :=
  assemble scalar11 sum11 full11

end
end Theory.KitaevCut.PackedCut
