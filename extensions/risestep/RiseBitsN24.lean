import RiseBitsSlice
import CutMoreN24

/-!
# Local overlaps on 24 free bits, checked in groups of 524288 entries
-/

set_option maxRecDepth 65536
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.RiseBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits CutDot
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

theorem slice24_R_0 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_16 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_8 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_24 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_4 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_20 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_12 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_28 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_2 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_18 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_10 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_26 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_6 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_22 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_14 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_30 : fits 14 5 (((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_1 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_17 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_9 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_25 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_5 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_21 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_13 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_29 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_3 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_19 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_11 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_27 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_7 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_23 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice24_R_15 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice24_R_31 : fits 14 5 (((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem radius24 : fits 14 10 grid24.Z = true :=
    (part_size (k := 14) (c := 9) (A := grid24.Z)
      (part_size (k := 14) (c := 8) (A := (grid24.Z ∘ Sum.inl))
        (part_size (k := 14) (c := 7) (A := ((grid24.Z ∘ Sum.inl) ∘ Sum.inl))
          (part_size (k := 14) (c := 6) (A := (((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              slice24_R_0
              slice24_R_16)
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              slice24_R_8
              slice24_R_24))
          (part_size (k := 14) (c := 6) (A := (((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              slice24_R_4
              slice24_R_20)
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              slice24_R_12
              slice24_R_28)))
        (part_size (k := 14) (c := 7) (A := ((grid24.Z ∘ Sum.inl) ∘ Sum.inr))
          (part_size (k := 14) (c := 6) (A := (((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              slice24_R_2
              slice24_R_18)
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              slice24_R_10
              slice24_R_26))
          (part_size (k := 14) (c := 6) (A := (((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              slice24_R_6
              slice24_R_22)
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              slice24_R_14
              slice24_R_30))))
      (part_size (k := 14) (c := 8) (A := (grid24.Z ∘ Sum.inr))
        (part_size (k := 14) (c := 7) (A := ((grid24.Z ∘ Sum.inr) ∘ Sum.inl))
          (part_size (k := 14) (c := 6) (A := (((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              slice24_R_1
              slice24_R_17)
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              slice24_R_9
              slice24_R_25))
          (part_size (k := 14) (c := 6) (A := (((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              slice24_R_5
              slice24_R_21)
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              slice24_R_13
              slice24_R_29)))
        (part_size (k := 14) (c := 7) (A := ((grid24.Z ∘ Sum.inr) ∘ Sum.inr))
          (part_size (k := 14) (c := 6) (A := (((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              slice24_R_3
              slice24_R_19)
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              slice24_R_11
              slice24_R_27))
          (part_size (k := 14) (c := 6) (A := (((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              slice24_R_7
              slice24_R_23)
            (part_size (k := 14) (c := 5) (A := ((((grid24.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              slice24_R_15
              slice24_R_31)))))

theorem slice24_0_0 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 234654519909 = true := by
  decide +kernel

theorem slice24_0_16 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 56275237262 = true := by
  decide +kernel

theorem slice24_0_8 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 42980338768 = true := by
  decide +kernel

theorem slice24_0_24 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 35664262645 = true := by
  decide +kernel

theorem slice24_0_4 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 42581200496 = true := by
  decide +kernel

theorem slice24_0_20 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 22993663702 = true := by
  decide +kernel

theorem slice24_0_12 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 26994944356 = true := by
  decide +kernel

theorem slice24_0_28 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 23269477381 = true := by
  decide +kernel

theorem slice24_0_2 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 40409744174 = true := by
  decide +kernel

theorem slice24_0_18 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 15727820655 = true := by
  decide +kernel

theorem slice24_0_10 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 18037581666 = true := by
  decide +kernel

theorem slice24_0_26 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 13227164237 = true := by
  decide +kernel

theorem slice24_0_6 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 24474246873 = true := by
  decide +kernel

theorem slice24_0_22 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 13259555709 = true := by
  decide +kernel

theorem slice24_0_14 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 17622561483 = true := by
  decide +kernel

theorem slice24_0_30 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 13636538735 = true := by
  decide +kernel

theorem overlap24_0 : sample 14 10 grid24.X 0 = 1224153 :=
  near_exact
    (partial_zero (k := 14) (c := 9) (A := grid24.X)
      (partial_sum (B := (grid24.X ∘ Sum.inr)) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_sum (B := ((grid24.X ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_sum (B := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_0_0)
              (leaf slice24_0_16))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_0_8)
              (leaf slice24_0_24)))
          (partial_sum (B := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_0_4)
              (leaf slice24_0_20))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_0_12)
              (leaf slice24_0_28))))
        (partial_sum (B := ((grid24.X ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_sum (B := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_0_2)
              (leaf slice24_0_18))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_0_10)
              (leaf slice24_0_26)))
          (partial_sum (B := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_0_6)
              (leaf slice24_0_22))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_0_14)
              (leaf slice24_0_30))))))
    (by decide) (by decide)

theorem slice24_1_0 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 379404284006 = true := by
  decide +kernel

theorem slice24_1_16 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 101120822291 = true := by
  decide +kernel

theorem slice24_1_8 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 84229098100 = true := by
  decide +kernel

theorem slice24_1_24 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 65305191689 = true := by
  decide +kernel

theorem slice24_1_4 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 73698676350 = true := by
  decide +kernel

theorem slice24_1_20 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 42034913256 = true := by
  decide +kernel

theorem slice24_1_12 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 50990782459 = true := by
  decide +kernel

theorem slice24_1_28 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 41897858169 = true := by
  decide +kernel

theorem slice24_1_1 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 24843451748 = true := by
  decide +kernel

theorem slice24_1_17 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 8746145679 = true := by
  decide +kernel

theorem slice24_1_9 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 9181947913 = true := by
  decide +kernel

theorem slice24_1_25 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 7220730201 = true := by
  decide +kernel

theorem slice24_1_5 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 14145966603 = true := by
  decide +kernel

theorem slice24_1_21 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 7251600832 = true := by
  decide +kernel

theorem slice24_1_13 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 9319521561 = true := by
  decide +kernel

theorem slice24_1_29 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 7573649370 = true := by
  decide +kernel

theorem overlap24_1 : sample 14 10 grid24.X 1 = 1431271 :=
  near_exact
    (partial_step (i := 0) (k := 14) (c := 9) (A := grid24.X)
      (partial_zero (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_sum (B := ((grid24.X ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_sum (B := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_1_0)
              (leaf slice24_1_16))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_1_8)
              (leaf slice24_1_24)))
          (partial_sum (B := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_1_4)
              (leaf slice24_1_20))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_1_12)
              (leaf slice24_1_28)))))
      (partial_zero (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_sum (B := ((grid24.X ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_sum (B := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_1_1)
              (leaf slice24_1_17))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_1_9)
              (leaf slice24_1_25)))
          (partial_sum (B := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_1_5)
              (leaf slice24_1_21))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_1_13)
              (leaf slice24_1_29))))))
    (by decide) (by decide)

theorem slice24_2_0 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 568288270633 = true := by
  decide +kernel

theorem slice24_2_16 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 177117961325 = true := by
  decide +kernel

theorem slice24_2_8 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 139204548219 = true := by
  decide +kernel

theorem slice24_2_24 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 112666276963 = true := by
  decide +kernel

theorem slice24_2_2 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 48488512404 = true := by
  decide +kernel

theorem slice24_2_18 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 23924305579 = true := by
  decide +kernel

theorem slice24_2_10 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 30875150308 = true := by
  decide +kernel

theorem slice24_2_26 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 24262636176 = true := by
  decide +kernel

theorem slice24_2_1 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 17170605340 = true := by
  decide +kernel

theorem slice24_2_17 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 7271138948 = true := by
  decide +kernel

theorem slice24_2_9 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 8329462754 = true := by
  decide +kernel

theorem slice24_2_25 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 7358709655 = true := by
  decide +kernel

theorem slice24_2_3 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 20328142194 = true := by
  decide +kernel

theorem slice24_2_19 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 8711482337 = true := by
  decide +kernel

theorem slice24_2_11 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 10295629137 = true := by
  decide +kernel

theorem slice24_2_27 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 7419662512 = true := by
  decide +kernel

theorem overlap24_2 : sample 14 10 grid24.X 2 = 1671507 :=
  near_exact
    (partial_step (i := 1) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 0) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_zero (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_sum (B := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_2_0)
              (leaf slice24_2_16))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_2_8)
              (leaf slice24_2_24))))
        (partial_zero (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_sum (B := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_2_2)
              (leaf slice24_2_18))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_2_10)
              (leaf slice24_2_26)))))
      (partial_step (i := 0) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_zero (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_sum (B := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_2_1)
              (leaf slice24_2_17))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_2_9)
              (leaf slice24_2_25))))
        (partial_zero (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_sum (B := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_2_3)
              (leaf slice24_2_19))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_2_11)
              (leaf slice24_2_27))))))
    (by decide) (by decide)

theorem slice24_3_0 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 832937205747 = true := by
  decide +kernel

theorem slice24_3_16 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 285691834541 = true := by
  decide +kernel

theorem slice24_3_4 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 91972214361 = true := by
  decide +kernel

theorem slice24_3_20 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 69846610129 = true := by
  decide +kernel

theorem slice24_3_2 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 36403751142 = true := by
  decide +kernel

theorem slice24_3_18 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 23100744213 = true := by
  decide +kernel

theorem slice24_3_6 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 40606250887 = true := by
  decide +kernel

theorem slice24_3_22 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 25192426133 = true := by
  decide +kernel

theorem slice24_3_1 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 11185144119 = true := by
  decide +kernel

theorem slice24_3_17 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 7017566667 = true := by
  decide +kernel

theorem slice24_3_5 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 12360099516 = true := by
  decide +kernel

theorem slice24_3_21 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 7655958559 = true := by
  decide +kernel

theorem slice24_3_3 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 19569611320 = true := by
  decide +kernel

theorem slice24_3_19 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 8994424632 = true := by
  decide +kernel

theorem slice24_3_7 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 10543077897 = true := by
  decide +kernel

theorem slice24_3_23 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 7175634791 = true := by
  decide +kernel

theorem overlap24_3 : sample 14 10 grid24.X 3 = 1861120 :=
  near_exact
    (partial_step (i := 2) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 1) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_step (i := 0) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_zero (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_3_0)
              (leaf slice24_3_16)))
          (partial_zero (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_3_4)
              (leaf slice24_3_20))))
        (partial_step (i := 0) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_zero (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_3_2)
              (leaf slice24_3_18)))
          (partial_zero (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_sum (B := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_3_6)
              (leaf slice24_3_22)))))
      (partial_step (i := 1) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_step (i := 0) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_zero (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_3_1)
              (leaf slice24_3_17)))
          (partial_zero (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_3_5)
              (leaf slice24_3_21))))
        (partial_step (i := 0) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_zero (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_3_3)
              (leaf slice24_3_19)))
          (partial_zero (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_sum (B := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_3_7)
              (leaf slice24_3_23))))))
    (by decide) (by decide)

theorem slice24_4_0 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 1210399316750 = true := by
  decide +kernel

theorem slice24_4_8 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 189035816924 = true := by
  decide +kernel

theorem slice24_4_4 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 76657124096 = true := by
  decide +kernel

theorem slice24_4_12 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 82222168122 = true := by
  decide +kernel

theorem slice24_4_2 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 27908695987 = true := by
  decide +kernel

theorem slice24_4_10 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 28642392593 = true := by
  decide +kernel

theorem slice24_4_6 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 39183269326 = true := by
  decide +kernel

theorem slice24_4_14 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 25654019755 = true := by
  decide +kernel

theorem slice24_4_1 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 9305189772 = true := by
  decide +kernel

theorem slice24_4_9 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 8022394408 = true := by
  decide +kernel

theorem slice24_4_5 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 12386601509 = true := by
  decide +kernel

theorem slice24_4_13 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 7578437951 = true := by
  decide +kernel

theorem slice24_4_3 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 20973768307 = true := by
  decide +kernel

theorem slice24_4_11 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 8103670878 = true := by
  decide +kernel

theorem slice24_4_7 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 7948094576 = true := by
  decide +kernel

theorem slice24_4_15 : neat (blockDot 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 9218168175 = true := by
  decide +kernel

theorem overlap24_4 : sample 14 10 grid24.X 4 = 2019609 :=
  near_exact
    (partial_step (i := 3) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 2) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_step (i := 1) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 0) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_4_0))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_4_8)))
          (partial_step (i := 0) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_4_4))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_4_12))))
        (partial_step (i := 1) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 0) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_4_2))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_4_10)))
          (partial_step (i := 0) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_4_6))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_4_14)))))
      (partial_step (i := 2) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_step (i := 1) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 0) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_4_1))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_4_9)))
          (partial_step (i := 0) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_4_5))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_4_13))))
        (partial_step (i := 1) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 0) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_4_3))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_4_11)))
          (partial_step (i := 0) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_4_7))
            (partial_zero (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_4_15))))))
    (by decide) (by decide)

theorem slice24_5_0 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 2554740552393 = true := by
  decide +kernel

theorem slice24_5_16 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 421214637814 = true := by
  decide +kernel

theorem slice24_5_8 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 181007179003 = true := by
  decide +kernel

theorem slice24_5_24 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 190110033624 = true := by
  decide +kernel

theorem slice24_5_4 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 73371217778 = true := by
  decide +kernel

theorem slice24_5_20 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 72246641590 = true := by
  decide +kernel

theorem slice24_5_12 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 96415936327 = true := by
  decide +kernel

theorem slice24_5_28 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 65241607484 = true := by
  decide +kernel

theorem slice24_5_2 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 29338058663 = true := by
  decide +kernel

theorem slice24_5_18 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 23851655425 = true := by
  decide +kernel

theorem slice24_5_10 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 34899872407 = true := by
  decide +kernel

theorem slice24_5_26 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 22101369484 = true := by
  decide +kernel

theorem slice24_5_6 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 55618041628 = true := by
  decide +kernel

theorem slice24_5_22 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 23196708825 = true := by
  decide +kernel

theorem slice24_5_14 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 23541703176 = true := by
  decide +kernel

theorem slice24_5_30 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 26103273438 = true := by
  decide +kernel

theorem slice24_5_1 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 10289172695 = true := by
  decide +kernel

theorem slice24_5_17 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 7407211961 = true := by
  decide +kernel

theorem slice24_5_9 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 9333528790 = true := by
  decide +kernel

theorem slice24_5_25 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 6571793262 = true := by
  decide +kernel

theorem slice24_5_5 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 18331203236 = true := by
  decide +kernel

theorem slice24_5_21 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 6906750834 = true := by
  decide +kernel

theorem slice24_5_13 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 6743466242 = true := by
  decide +kernel

theorem slice24_5_29 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 8020966299 = true := by
  decide +kernel

theorem slice24_5_3 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 34669302640 = true := by
  decide +kernel

theorem slice24_5_19 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 10070345178 = true := by
  decide +kernel

theorem slice24_5_11 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 8012290956 = true := by
  decide +kernel

theorem slice24_5_27 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 7844362907 = true := by
  decide +kernel

theorem slice24_5_7 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 7818762138 = true := by
  decide +kernel

theorem slice24_5_23 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 7239171300 = true := by
  decide +kernel

theorem slice24_5_15 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 11255078949 = true := by
  decide +kernel

theorem slice24_5_31 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 6908667892 = true := by
  decide +kernel

theorem overlap24_5 : sample 14 10 grid24.X 5 = 2151253 :=
  near_exact
    (partial_step (i := 4) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 3) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_step (i := 2) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 1) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_5_0)
              (leaf slice24_5_16))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_5_8)
              (leaf slice24_5_24)))
          (partial_step (i := 1) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_5_4)
              (leaf slice24_5_20))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_5_12)
              (leaf slice24_5_28))))
        (partial_step (i := 2) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 1) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_5_2)
              (leaf slice24_5_18))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_5_10)
              (leaf slice24_5_26)))
          (partial_step (i := 1) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_5_6)
              (leaf slice24_5_22))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_5_14)
              (leaf slice24_5_30)))))
      (partial_step (i := 3) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_step (i := 2) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 1) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_5_1)
              (leaf slice24_5_17))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_5_9)
              (leaf slice24_5_25)))
          (partial_step (i := 1) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_5_5)
              (leaf slice24_5_21))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_5_13)
              (leaf slice24_5_29))))
        (partial_step (i := 2) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 1) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_5_3)
              (leaf slice24_5_19))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_5_11)
              (leaf slice24_5_27)))
          (partial_step (i := 1) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_5_7)
              (leaf slice24_5_23))
            (partial_step (i := 0) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_5_15)
              (leaf slice24_5_31))))))
    (by decide) (by decide)

theorem slice24_6_0 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 2192393006043 = true := by
  decide +kernel

theorem slice24_6_16 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) (-7020125219) = true := by
  decide +kernel

theorem slice24_6_8 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 3964380243 = true := by
  decide +kernel

theorem slice24_6_24 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) 33846150456 = true := by
  decide +kernel

theorem slice24_6_4 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 8519838434 = true := by
  decide +kernel

theorem slice24_6_20 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 15388388224 = true := by
  decide +kernel

theorem slice24_6_12 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 37608383414 = true := by
  decide +kernel

theorem slice24_6_28 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) (-2334474540) = true := by
  decide +kernel

theorem slice24_6_2 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 5302495810 = true := by
  decide +kernel

theorem slice24_6_18 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 3856052272 = true := by
  decide +kernel

theorem slice24_6_10 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 15035941633 = true := by
  decide +kernel

theorem slice24_6_26 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) (-1517847019) = true := by
  decide +kernel

theorem slice24_6_6 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 30600592951 = true := by
  decide +kernel

theorem slice24_6_22 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 532340068 = true := by
  decide +kernel

theorem slice24_6_14 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 1375700537 = true := by
  decide +kernel

theorem slice24_6_30 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) 5651296022 = true := by
  decide +kernel

theorem slice24_6_1 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 2373880724 = true := by
  decide +kernel

theorem slice24_6_17 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 1122022219 = true := by
  decide +kernel

theorem slice24_6_9 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 3546364359 = true := by
  decide +kernel

theorem slice24_6_25 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) (-389004714) = true := by
  decide +kernel

theorem slice24_6_5 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 10433732258 = true := by
  decide +kernel

theorem slice24_6_21 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 220689622 = true := by
  decide +kernel

theorem slice24_6_13 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 180039193 = true := by
  decide +kernel

theorem slice24_6_29 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) 1850511640 = true := by
  decide +kernel

theorem slice24_6_3 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 23412422390 = true := by
  decide +kernel

theorem slice24_6_19 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 118938763 = true := by
  decide +kernel

theorem slice24_6_11 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 505183121 = true := by
  decide +kernel

theorem slice24_6_27 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) 1205945356 = true := by
  decide +kernel

theorem slice24_6_7 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 1095391133 = true := by
  decide +kernel

theorem slice24_6_23 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 1502516387 = true := by
  decide +kernel

theorem slice24_6_15 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 4965337982 = true := by
  decide +kernel

theorem slice24_6_31 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) (-282110213) = true := by
  decide +kernel

theorem overlap24_6 : sample 14 10 grid24.X 6 = 2259991 :=
  near_exact
    (partial_step (i := 5) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 4) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_step (i := 3) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 2) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_6_0)
              (leaf slice24_6_16))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_6_8)
              (leaf slice24_6_24)))
          (partial_step (i := 2) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_6_4)
              (leaf slice24_6_20))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_6_12)
              (leaf slice24_6_28))))
        (partial_step (i := 3) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 2) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_6_2)
              (leaf slice24_6_18))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_6_10)
              (leaf slice24_6_26)))
          (partial_step (i := 2) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_6_6)
              (leaf slice24_6_22))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_6_14)
              (leaf slice24_6_30)))))
      (partial_step (i := 4) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_step (i := 3) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 2) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_6_1)
              (leaf slice24_6_17))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_6_9)
              (leaf slice24_6_25)))
          (partial_step (i := 2) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_6_5)
              (leaf slice24_6_21))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_6_13)
              (leaf slice24_6_29))))
        (partial_step (i := 3) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 2) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_6_3)
              (leaf slice24_6_19))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_6_11)
              (leaf slice24_6_27)))
          (partial_step (i := 2) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_6_7)
              (leaf slice24_6_23))
            (partial_step (i := 1) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_6_15)
              (leaf slice24_6_31))))))
    (by decide) (by decide)

theorem slice24_7_0 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 2229090065718 = true := by
  decide +kernel

theorem slice24_7_16 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) (-28912347178) = true := by
  decide +kernel

theorem slice24_7_8 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) (-5819597501) = true := by
  decide +kernel

theorem slice24_7_24 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) 42990757850 = true := by
  decide +kernel

theorem slice24_7_4 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 3022841175 = true := by
  decide +kernel

theorem slice24_7_20 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) 19559833136 = true := by
  decide +kernel

theorem slice24_7_12 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) 34292025747 = true := by
  decide +kernel

theorem slice24_7_28 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) (-4420904233) = true := by
  decide +kernel

theorem slice24_7_2 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 2599032127 = true := by
  decide +kernel

theorem slice24_7_18 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) 5370643821 = true := by
  decide +kernel

theorem slice24_7_10 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) 13149829194 = true := by
  decide +kernel

theorem slice24_7_26 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) (-2047415678) = true := by
  decide +kernel

theorem slice24_7_6 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 28329649240 = true := by
  decide +kernel

theorem slice24_7_22 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) (-639085675) = true := by
  decide +kernel

theorem slice24_7_14 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) (-149170745) = true := by
  decide +kernel

theorem slice24_7_30 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) 6747913895 = true := by
  decide +kernel

theorem slice24_7_1 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 1307574867 = true := by
  decide +kernel

theorem slice24_7_17 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) 1576497577 = true := by
  decide +kernel

theorem slice24_7_9 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) 3036822318 = true := by
  decide +kernel

theorem slice24_7_25 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) (-552349081) = true := by
  decide +kernel

theorem slice24_7_5 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 9719364978 = true := by
  decide +kernel

theorem slice24_7_21 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) (-127084225) = true := by
  decide +kernel

theorem slice24_7_13 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) (-188944677) = true := by
  decide +kernel

theorem slice24_7_29 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) 2167756522 = true := by
  decide +kernel

theorem slice24_7_3 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 22297586207 = true := by
  decide +kernel

theorem slice24_7_19 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) (-372454589) = true := by
  decide +kernel

theorem slice24_7_11 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) (-19061832) = true := by
  decide +kernel

theorem slice24_7_27 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) 1611805631 = true := by
  decide +kernel

theorem slice24_7_7 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 460843679 = true := by
  decide +kernel

theorem slice24_7_23 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) 1848126060 = true := by
  decide +kernel

theorem slice24_7_15 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) 4457034606 = true := by
  decide +kernel

theorem slice24_7_31 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) (-480571788) = true := by
  decide +kernel

theorem overlap24_7 : sample 14 10 grid24.X 7 = 2348503 :=
  near_exact
    (partial_step (i := 6) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 5) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_step (i := 4) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 3) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_7_0)
              (leaf slice24_7_16))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_7_8)
              (leaf slice24_7_24)))
          (partial_step (i := 3) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_7_4)
              (leaf slice24_7_20))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_7_12)
              (leaf slice24_7_28))))
        (partial_step (i := 4) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 3) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_7_2)
              (leaf slice24_7_18))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_7_10)
              (leaf slice24_7_26)))
          (partial_step (i := 3) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_7_6)
              (leaf slice24_7_22))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_7_14)
              (leaf slice24_7_30)))))
      (partial_step (i := 5) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_step (i := 4) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 3) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_7_1)
              (leaf slice24_7_17))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_7_9)
              (leaf slice24_7_25)))
          (partial_step (i := 3) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_7_5)
              (leaf slice24_7_21))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_7_13)
              (leaf slice24_7_29))))
        (partial_step (i := 4) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 3) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_7_3)
              (leaf slice24_7_19))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_7_11)
              (leaf slice24_7_27)))
          (partial_step (i := 3) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_7_7)
              (leaf slice24_7_23))
            (partial_step (i := 2) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_7_15)
              (leaf slice24_7_31))))))
    (by decide) (by decide)

theorem slice24_8_0 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 2263096224461 = true := by
  decide +kernel

theorem slice24_8_16 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) (-49387383273) = true := by
  decide +kernel

theorem slice24_8_8 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) (-16884188171) = true := by
  decide +kernel

theorem slice24_8_24 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) 41182813103 = true := by
  decide +kernel

theorem slice24_8_4 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) (-2427913715) = true := by
  decide +kernel

theorem slice24_8_20 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) 17678974377 = true := by
  decide +kernel

theorem slice24_8_12 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) 32533254921 = true := by
  decide +kernel

theorem slice24_8_28 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) (-7642992234) = true := by
  decide +kernel

theorem slice24_8_2 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 219545848 = true := by
  decide +kernel

theorem slice24_8_18 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) 4810873881 = true := by
  decide +kernel

theorem slice24_8_10 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) 12444407135 = true := by
  decide +kernel

theorem slice24_8_26 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) (-2995474766) = true := by
  decide +kernel

theorem slice24_8_6 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) 27056407011 = true := by
  decide +kernel

theorem slice24_8_22 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) (-1935560723) = true := by
  decide +kernel

theorem slice24_8_14 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) (-1572028048) = true := by
  decide +kernel

theorem slice24_8_30 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) 6248453783 = true := by
  decide +kernel

theorem slice24_8_1 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 420001601 = true := by
  decide +kernel

theorem slice24_8_17 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) 1397951722 = true := by
  decide +kernel

theorem slice24_8_9 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) 2859401297 = true := by
  decide +kernel

theorem slice24_8_25 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) (-839151577) = true := by
  decide +kernel

theorem slice24_8_5 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) 9274240536 = true := by
  decide +kernel

theorem slice24_8_21 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) (-509068221) = true := by
  decide +kernel

theorem slice24_8_13 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) (-565294686) = true := by
  decide +kernel

theorem slice24_8_29 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) 2006324579 = true := by
  decide +kernel

theorem slice24_8_3 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 21768407943 = true := by
  decide +kernel

theorem slice24_8_19 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) (-895843089) = true := by
  decide +kernel

theorem slice24_8_11 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) (-517799910) = true := by
  decide +kernel

theorem slice24_8_27 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) 1518744057 = true := by
  decide +kernel

theorem slice24_8_7 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) (-127862031) = true := by
  decide +kernel

theorem slice24_8_23 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) 1662117483 = true := by
  decide +kernel

theorem slice24_8_15 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) 4214394394 = true := by
  decide +kernel

theorem slice24_8_31 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) (-802931484) = true := by
  decide +kernel

theorem overlap24_8 : sample 14 10 grid24.X 8 = 2418724 :=
  near_exact
    (partial_step (i := 7) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 6) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_step (i := 5) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 4) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_8_0)
              (leaf slice24_8_16))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_8_8)
              (leaf slice24_8_24)))
          (partial_step (i := 4) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_8_4)
              (leaf slice24_8_20))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_8_12)
              (leaf slice24_8_28))))
        (partial_step (i := 5) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 4) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_8_2)
              (leaf slice24_8_18))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_8_10)
              (leaf slice24_8_26)))
          (partial_step (i := 4) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_8_6)
              (leaf slice24_8_22))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_8_14)
              (leaf slice24_8_30)))))
      (partial_step (i := 6) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_step (i := 5) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 4) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_8_1)
              (leaf slice24_8_17))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_8_9)
              (leaf slice24_8_25)))
          (partial_step (i := 4) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_8_5)
              (leaf slice24_8_21))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_8_13)
              (leaf slice24_8_29))))
        (partial_step (i := 5) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 4) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_8_3)
              (leaf slice24_8_19))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_8_11)
              (leaf slice24_8_27)))
          (partial_step (i := 4) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_8_7)
              (leaf slice24_8_23))
            (partial_step (i := 3) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_8_15)
              (leaf slice24_8_31))))))
    (by decide) (by decide)

theorem slice24_9_0 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) 2297014718642 = true := by
  decide +kernel

theorem slice24_9_16 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) (-59124028740) = true := by
  decide +kernel

theorem slice24_9_8 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) (-20975712639) = true := by
  decide +kernel

theorem slice24_9_24 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) 42487783619 = true := by
  decide +kernel

theorem slice24_9_4 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) (-4814456824) = true := by
  decide +kernel

theorem slice24_9_20 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) 17788474712 = true := by
  decide +kernel

theorem slice24_9_12 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) 32235791693 = true := by
  decide +kernel

theorem slice24_9_28 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) (-8762287097) = true := by
  decide +kernel

theorem slice24_9_2 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) (-921437254) = true := by
  decide +kernel

theorem slice24_9_18 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) 4911873257 = true := by
  decide +kernel

theorem slice24_9_10 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) 12215751954 = true := by
  decide +kernel

theorem slice24_9_26 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) (-3283400278) = true := by
  decide +kernel

theorem slice24_9_6 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) 26705065610 = true := by
  decide +kernel

theorem slice24_9_22 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) (-2493979683) = true := by
  decide +kernel

theorem slice24_9_14 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) (-2166739671) = true := by
  decide +kernel

theorem slice24_9_30 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) 6298423609 = true := by
  decide +kernel

theorem slice24_9_1 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) (-36009389) = true := by
  decide +kernel

theorem slice24_9_17 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) 1428143838 = true := by
  decide +kernel

theorem slice24_9_9 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) 2803641253 = true := by
  decide +kernel

theorem slice24_9_25 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) (-925351650) = true := by
  decide +kernel

theorem slice24_9_5 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) 9138455216 = true := by
  decide +kernel

theorem slice24_9_21 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) (-684242104) = true := by
  decide +kernel

theorem slice24_9_13 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) (-712862988) = true := by
  decide +kernel

theorem slice24_9_29 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) 2011778138 = true := by
  decide +kernel

theorem slice24_9_3 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) 21650981655 = true := by
  decide +kernel

theorem slice24_9_19 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) (-1135238345) = true := by
  decide +kernel

theorem slice24_9_11 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) (-722097242) = true := by
  decide +kernel

theorem slice24_9_27 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) 1568012075 = true := by
  decide +kernel

theorem slice24_9_7 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) (-394214744) = true := by
  decide +kernel

theorem slice24_9_23 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) 1669301300 = true := by
  decide +kernel

theorem slice24_9_15 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) 4146613508 = true := by
  decide +kernel

theorem slice24_9_31 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) (-914034079) = true := by
  decide +kernel

theorem overlap24_9 : sample 14 10 grid24.X 9 = 2472058 :=
  near_exact
    (partial_step (i := 8) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 7) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_step (i := 6) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 5) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_9_0)
              (leaf slice24_9_16))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_9_8)
              (leaf slice24_9_24)))
          (partial_step (i := 5) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_9_4)
              (leaf slice24_9_20))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_9_12)
              (leaf slice24_9_28))))
        (partial_step (i := 6) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 5) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_9_2)
              (leaf slice24_9_18))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_9_10)
              (leaf slice24_9_26)))
          (partial_step (i := 5) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_9_6)
              (leaf slice24_9_22))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_9_14)
              (leaf slice24_9_30)))))
      (partial_step (i := 7) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_step (i := 6) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 5) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_9_1)
              (leaf slice24_9_17))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_9_9)
              (leaf slice24_9_25)))
          (partial_step (i := 5) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_9_5)
              (leaf slice24_9_21))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_9_13)
              (leaf slice24_9_29))))
        (partial_step (i := 6) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 5) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_9_3)
              (leaf slice24_9_19))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_9_11)
              (leaf slice24_9_27)))
          (partial_step (i := 5) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_9_7)
              (leaf slice24_9_23))
            (partial_step (i := 4) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_9_15)
              (leaf slice24_9_31))))))
    (by decide) (by decide)

theorem slice24_10_0 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) 2322471054374 = true := by
  decide +kernel

theorem slice24_10_16 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) (-64676489591) = true := by
  decide +kernel

theorem slice24_10_8 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) (-23765043223) = true := by
  decide +kernel

theorem slice24_10_24 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) 43118204347 = true := by
  decide +kernel

theorem slice24_10_4 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) (-6419616564) = true := by
  decide +kernel

theorem slice24_10_20 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) 17716866012 = true := by
  decide +kernel

theorem slice24_10_12 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) 32204184013 = true := by
  decide +kernel

theorem slice24_10_28 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) (-9524934893) = true := by
  decide +kernel

theorem slice24_10_2 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) (-1695836557) = true := by
  decide +kernel

theorem slice24_10_18 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) 4916483849 = true := by
  decide +kernel

theorem slice24_10_10 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) 12150604887 = true := by
  decide +kernel

theorem slice24_10_26 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) (-3482954098) = true := by
  decide +kernel

theorem slice24_10_6 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) 26581173331 = true := by
  decide +kernel

theorem slice24_10_22 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) (-2839756225) = true := by
  decide +kernel

theorem slice24_10_14 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) (-2563073393) = true := by
  decide +kernel

theorem slice24_10_30 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) 6309210556 = true := by
  decide +kernel

theorem slice24_10_1 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) (-347738838) = true := by
  decide +kernel

theorem slice24_10_17 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) 1428737505 = true := by
  decide +kernel

theorem slice24_10_9 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) 2789596788 = true := by
  decide +kernel

theorem slice24_10_25 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) (-985477386) = true := by
  decide +kernel

theorem slice24_10_5 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) 9081387087 = true := by
  decide +kernel

theorem slice24_10_21 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) (-792430991) = true := by
  decide +kernel

theorem slice24_10_13 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) (-811562748) = true := by
  decide +kernel

theorem slice24_10_29 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) 2010020690 = true := by
  decide +kernel

theorem slice24_10_3 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) 21636770884 = true := by
  decide +kernel

theorem slice24_10_19 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) (-1279986102) = true := by
  decide +kernel

theorem slice24_10_11 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) (-858907512) = true := by
  decide +kernel

theorem slice24_10_27 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) 1588895527 = true := by
  decide +kernel

theorem slice24_10_7 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) (-574218393) = true := by
  decide +kernel

theorem slice24_10_23 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) 1662624186 = true := by
  decide +kernel

theorem slice24_10_15 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) 4124705990 = true := by
  decide +kernel

theorem slice24_10_31 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) (-990114002) = true := by
  decide +kernel

theorem overlap24_10 : sample 14 10 grid24.X 10 = 2509497 :=
  near_exact
    (partial_step (i := 9) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 8) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_step (i := 7) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 6) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_10_0)
              (leaf slice24_10_16))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_10_8)
              (leaf slice24_10_24)))
          (partial_step (i := 6) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_10_4)
              (leaf slice24_10_20))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_10_12)
              (leaf slice24_10_28))))
        (partial_step (i := 7) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 6) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_10_2)
              (leaf slice24_10_18))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_10_10)
              (leaf slice24_10_26)))
          (partial_step (i := 6) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_10_6)
              (leaf slice24_10_22))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_10_14)
              (leaf slice24_10_30)))))
      (partial_step (i := 8) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_step (i := 7) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 6) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_10_1)
              (leaf slice24_10_17))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_10_9)
              (leaf slice24_10_25)))
          (partial_step (i := 6) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_10_5)
              (leaf slice24_10_21))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_10_13)
              (leaf slice24_10_29))))
        (partial_step (i := 7) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 6) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_10_3)
              (leaf slice24_10_19))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_10_11)
              (leaf slice24_10_27)))
          (partial_step (i := 6) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_10_7)
              (leaf slice24_10_23))
            (partial_step (i := 5) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_10_15)
              (leaf slice24_10_31))))))
    (by decide) (by decide)

theorem slice24_11_0 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) 2336926100983 = true := by
  decide +kernel

theorem slice24_11_16 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) (-68053106803) = true := by
  decide +kernel

theorem slice24_11_8 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) (-25434727464) = true := by
  decide +kernel

theorem slice24_11_24 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) 43665284763 = true := by
  decide +kernel

theorem slice24_11_4 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) (-7418694722) = true := by
  decide +kernel

theorem slice24_11_20 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) 17754097628 = true := by
  decide +kernel

theorem slice24_11_12 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) 32225918969 = true := by
  decide +kernel

theorem slice24_11_28 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) (-9988375691) = true := by
  decide +kernel

theorem slice24_11_2 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) (-2194428971) = true := by
  decide +kernel

theorem slice24_11_18 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) 4948281402 = true := by
  decide +kernel

theorem slice24_11_10 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) 12120039706 = true := by
  decide +kernel

theorem slice24_11_26 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) (-3603096619) = true := by
  decide +kernel

theorem slice24_11_6 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) 26514032836 = true := by
  decide +kernel

theorem slice24_11_22 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) (-3049632789) = true := by
  decide +kernel

theorem slice24_11_14 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) (-2810931684) = true := by
  decide +kernel

theorem slice24_11_30 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) 6339787654 = true := by
  decide +kernel

theorem slice24_11_1 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) (-553377989) = true := by
  decide +kernel

theorem slice24_11_17 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) 1438424179 = true := by
  decide +kernel

theorem slice24_11_9 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) 2784091881 = true := by
  decide +kernel

theorem slice24_11_25 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) (-1021760043) = true := by
  decide +kernel

theorem slice24_11_5 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) 9046910789 = true := by
  decide +kernel

theorem slice24_11_21 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) (-858985939) = true := by
  decide +kernel

theorem slice24_11_13 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) (-872634119) = true := by
  decide +kernel

theorem slice24_11_29 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) 2015806321 = true := by
  decide +kernel

theorem slice24_11_3 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) 21620195494 = true := by
  decide +kernel

theorem slice24_11_19 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) (-1368710366) = true := by
  decide +kernel

theorem slice24_11_11 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) (-943812612) = true := by
  decide +kernel

theorem slice24_11_27 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) 1608871243 = true := by
  decide +kernel

theorem slice24_11_7 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) (-688642759) = true := by
  decide +kernel

theorem slice24_11_23 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) 1666627425 = true := by
  decide +kernel

theorem slice24_11_15 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) 4114633478 = true := by
  decide +kernel

theorem slice24_11_31 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) (-1036904912) = true := by
  decide +kernel

theorem overlap24_11 : sample 14 10 grid24.X 11 = 2531706 :=
  near_exact
    (partial_step (i := 10) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 9) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_step (i := 8) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 7) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_11_0)
              (leaf slice24_11_16))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_11_8)
              (leaf slice24_11_24)))
          (partial_step (i := 7) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_11_4)
              (leaf slice24_11_20))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_11_12)
              (leaf slice24_11_28))))
        (partial_step (i := 8) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 7) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_11_2)
              (leaf slice24_11_18))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_11_10)
              (leaf slice24_11_26)))
          (partial_step (i := 7) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_11_6)
              (leaf slice24_11_22))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_11_14)
              (leaf slice24_11_30)))))
      (partial_step (i := 9) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_step (i := 8) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 7) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_11_1)
              (leaf slice24_11_17))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_11_9)
              (leaf slice24_11_25)))
          (partial_step (i := 7) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_11_5)
              (leaf slice24_11_21))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_11_13)
              (leaf slice24_11_29))))
        (partial_step (i := 8) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 7) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_11_3)
              (leaf slice24_11_19))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_11_11)
              (leaf slice24_11_27)))
          (partial_step (i := 7) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_11_7)
              (leaf slice24_11_23))
            (partial_step (i := 6) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_11_15)
              (leaf slice24_11_31))))))
    (by decide) (by decide)

theorem slice24_12_0 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 7) 2339354609185 = true := by
  decide +kernel

theorem slice24_12_16 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 7) (-70113348944) = true := by
  decide +kernel

theorem slice24_12_8 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 7) (-26519289881) = true := by
  decide +kernel

theorem slice24_12_24 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 7) 43952613501 = true := by
  decide +kernel

theorem slice24_12_4 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 7) (-8087469606) = true := by
  decide +kernel

theorem slice24_12_20 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 7) 17749849718 = true := by
  decide +kernel

theorem slice24_12_12 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 7) 32179339842 = true := by
  decide +kernel

theorem slice24_12_28 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 7) (-10289077649) = true := by
  decide +kernel

theorem slice24_12_2 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 7) (-2536010810) = true := by
  decide +kernel

theorem slice24_12_18 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 7) 4962093361 = true := by
  decide +kernel

theorem slice24_12_10 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 7) 12076787013 = true := by
  decide +kernel

theorem slice24_12_26 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 7) (-3680510744) = true := by
  decide +kernel

theorem slice24_12_6 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 7) 26405424867 = true := by
  decide +kernel

theorem slice24_12_22 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 7) (-3184490637) = true := by
  decide +kernel

theorem slice24_12_14 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 7) (-2976208782) = true := by
  decide +kernel

theorem slice24_12_30 : neat (total 14 5 (((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 7) 6350731965 = true := by
  decide +kernel

theorem slice24_12_1 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 7) (-696484540) = true := by
  decide +kernel

theorem slice24_12_17 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 7) 1443036913 = true := by
  decide +kernel

theorem slice24_12_9 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 7) 2775876863 = true := by
  decide +kernel

theorem slice24_12_25 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 7) (-1045471440) = true := by
  decide +kernel

theorem slice24_12_5 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 7) 9001085798 = true := by
  decide +kernel

theorem slice24_12_21 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 7) (-901884486) = true := by
  decide +kernel

theorem slice24_12_13 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 7) (-913029666) = true := by
  decide +kernel

theorem slice24_12_29 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 7) 2016588286 = true := by
  decide +kernel

theorem slice24_12_3 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 7) 21548888581 = true := by
  decide +kernel

theorem slice24_12_19 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 7) (-1425114745) = true := by
  decide +kernel

theorem slice24_12_11 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 7) (-1000393299) = true := by
  decide +kernel

theorem slice24_12_27 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 7) 1619787246 = true := by
  decide +kernel

theorem slice24_12_7 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 7) (-766562038) = true := by
  decide +kernel

theorem slice24_12_23 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 7) 1666916101 = true := by
  decide +kernel

theorem slice24_12_15 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 7) 4099629786 = true := by
  decide +kernel

theorem slice24_12_31 : neat (total 14 5 (((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 7) (-1067518441) = true := by
  decide +kernel

theorem overlap24_12 : sample 14 10 grid24.X 12 = 2539068 :=
  near_exact
    (partial_step (i := 11) (k := 14) (c := 9) (A := grid24.X)
      (partial_step (i := 10) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inl))
        (partial_step (i := 9) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 8) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_12_0)
              (leaf slice24_12_16))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_12_8)
              (leaf slice24_12_24)))
          (partial_step (i := 8) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_12_4)
              (leaf slice24_12_20))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_12_12)
              (leaf slice24_12_28))))
        (partial_step (i := 9) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 8) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_12_2)
              (leaf slice24_12_18))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_12_10)
              (leaf slice24_12_26)))
          (partial_step (i := 8) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_12_6)
              (leaf slice24_12_22))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_12_14)
              (leaf slice24_12_30)))))
      (partial_step (i := 10) (k := 14) (c := 8) (A := (grid24.X ∘ Sum.inr))
        (partial_step (i := 9) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 8) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_12_1)
              (leaf slice24_12_17))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_12_9)
              (leaf slice24_12_25)))
          (partial_step (i := 8) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_12_5)
              (leaf slice24_12_21))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_12_13)
              (leaf slice24_12_29))))
        (partial_step (i := 9) (k := 14) (c := 7) (A := ((grid24.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 8) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (leaf slice24_12_3)
              (leaf slice24_12_19))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (leaf slice24_12_11)
              (leaf slice24_12_27)))
          (partial_step (i := 8) (k := 14) (c := 6) (A := (((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (leaf slice24_12_7)
              (leaf slice24_12_23))
            (partial_step (i := 7) (k := 14) (c := 5) (A := ((((grid24.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (leaf slice24_12_15)
              (leaf slice24_12_31))))))
    (by decide) (by decide)

end
end Theory.KitaevCut.RiseBits
