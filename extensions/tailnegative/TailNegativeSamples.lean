import CutPlusN22
import RiseBitsRadius

/-!
# First-flip overlaps on the branches through depth three
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000000
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.TailNegative
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits CutDot RiseBits
noncomputable section

variable {n j k i m c : ℕ} {p h a : ℤ} {t r x y : ℝ}

set_option maxRecDepth 65536
set_option Elab.async false

theorem fits22 : fits 14 8 grid22.Z = true := by
  decide +kernel

theorem first0_0 : sample 14 8 grid22.X 0 = 1155981 := by
  decide +kernel

theorem first1_0 : sample 14 7 (grid22.X ∘ Sum.inl) 0 = 1507872 := by
  decide +kernel

theorem first1_1 : sample 14 7 (grid22.X ∘ Sum.inr) 0 = 159789 := by
  decide +kernel

theorem first2_0 : sample 14 6 ((grid22.X ∘ Sum.inl) ∘ Sum.inl) 0 = 1788757 := by
  decide +kernel

theorem first2_1 : sample 14 6 ((grid22.X ∘ Sum.inr) ∘ Sum.inl) 0 = 72620 := by
  decide +kernel

theorem first2_2 : sample 14 6 ((grid22.X ∘ Sum.inl) ∘ Sum.inr) 0 = 230607 := by
  decide +kernel

theorem first2_3 : sample 14 6 ((grid22.X ∘ Sum.inr) ∘ Sum.inr) 0 = 84590 := by
  decide +kernel

theorem first3_0 : sample 14 5 (((grid22.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0 = 2001059 := by
  decide +kernel

theorem first3_1 : sample 14 5 (((grid22.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0 = 32990 := by
  decide +kernel

theorem first3_2 : sample 14 5 (((grid22.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0 = 107617 := by
  decide +kernel

theorem first3_3 : sample 14 5 (((grid22.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0 = 51753 := by
  decide +kernel

theorem first3_4 : sample 14 5 (((grid22.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0 = 292028 := by
  decide +kernel

theorem first3_5 : sample 14 5 (((grid22.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0 = 36135 := by
  decide +kernel

theorem first3_6 : sample 14 5 (((grid22.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0 = 118854 := by
  decide +kernel

theorem first3_7 : sample 14 5 (((grid22.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0 = 31988 := by
  decide +kernel

end
end Theory.KitaevCut.TailNegative
