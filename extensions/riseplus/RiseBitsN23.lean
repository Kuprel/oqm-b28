import RiseBitsSlice
import CutStepN23

/-!
# Local overlaps on 23 free bits, checked in groups of 524288 entries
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

theorem slice23_R_0 : fits 14 5 ((((grid23.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice23_R_8 : fits 14 5 ((((grid23.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice23_R_4 : fits 14 5 ((((grid23.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice23_R_12 : fits 14 5 ((((grid23.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice23_R_2 : fits 14 5 ((((grid23.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice23_R_10 : fits 14 5 ((((grid23.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice23_R_6 : fits 14 5 ((((grid23.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice23_R_14 : fits 14 5 ((((grid23.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice23_R_1 : fits 14 5 ((((grid23.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice23_R_9 : fits 14 5 ((((grid23.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice23_R_5 : fits 14 5 ((((grid23.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice23_R_13 : fits 14 5 ((((grid23.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice23_R_3 : fits 14 5 ((((grid23.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice23_R_11 : fits 14 5 ((((grid23.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice23_R_7 : fits 14 5 ((((grid23.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice23_R_15 : fits 14 5 ((((grid23.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem radius23 : fits 14 9 grid23.Z = true :=
    (part_size (k := 14) (c := 8) (A := grid23.Z)
      (part_size (k := 14) (c := 7) (A := (grid23.Z ∘ Sum.inl))
        (part_size (k := 14) (c := 6) (A := ((grid23.Z ∘ Sum.inl) ∘ Sum.inl))
          (part_size (k := 14) (c := 5) (A := (((grid23.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            slice23_R_0
            slice23_R_8)
          (part_size (k := 14) (c := 5) (A := (((grid23.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            slice23_R_4
            slice23_R_12))
        (part_size (k := 14) (c := 6) (A := ((grid23.Z ∘ Sum.inl) ∘ Sum.inr))
          (part_size (k := 14) (c := 5) (A := (((grid23.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            slice23_R_2
            slice23_R_10)
          (part_size (k := 14) (c := 5) (A := (((grid23.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            slice23_R_6
            slice23_R_14)))
      (part_size (k := 14) (c := 7) (A := (grid23.Z ∘ Sum.inr))
        (part_size (k := 14) (c := 6) (A := ((grid23.Z ∘ Sum.inr) ∘ Sum.inl))
          (part_size (k := 14) (c := 5) (A := (((grid23.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            slice23_R_1
            slice23_R_9)
          (part_size (k := 14) (c := 5) (A := (((grid23.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            slice23_R_5
            slice23_R_13))
        (part_size (k := 14) (c := 6) (A := ((grid23.Z ∘ Sum.inr) ∘ Sum.inr))
          (part_size (k := 14) (c := 5) (A := (((grid23.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            slice23_R_3
            slice23_R_11)
          (part_size (k := 14) (c := 5) (A := (((grid23.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            slice23_R_7
            slice23_R_15))))

theorem slice23_0_0 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 282205478876 = true := by
  decide +kernel

theorem slice23_0_8 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 76462078477 = true := by
  decide +kernel

theorem slice23_0_4 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 63830323975 = true := by
  decide +kernel

theorem slice23_0_12 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 48856829713 = true := by
  decide +kernel

theorem slice23_0_2 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 54736145976 = true := by
  decide +kernel

theorem slice23_0_10 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 30421352641 = true := by
  decide +kernel

theorem slice23_0_6 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 36738145153 = true := by
  decide +kernel

theorem slice23_0_14 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 30391161934 = true := by
  decide +kernel

theorem overlap23_0 : sample 14 9 grid23.X 0 = 1189501 :=
  near_exact
    (partial_zero (k := 14) (c := 8) (A := grid23.X)
      (partial_sum (B := (grid23.X ∘ Sum.inr)) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_sum (B := ((grid23.X ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_sum (B := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_0_0)
            (leaf slice23_0_8))
          (partial_sum (B := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_0_4)
            (leaf slice23_0_12)))
        (partial_sum (B := ((grid23.X ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_sum (B := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_0_2)
            (leaf slice23_0_10))
          (partial_sum (B := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_0_6)
            (leaf slice23_0_14)))))
    (by decide) (by decide)

theorem slice23_1_0 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 465917321219 = true := by
  decide +kernel

theorem slice23_1_8 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 145348574960 = true := by
  decide +kernel

theorem slice23_1_4 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 112661843428 = true := by
  decide +kernel

theorem slice23_1_12 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 90307985479 = true := by
  decide +kernel

theorem slice23_1_1 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 32770562807 = true := by
  decide +kernel

theorem slice23_1_9 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 15964492341 = true := by
  decide +kernel

theorem slice23_1_5 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 20831466128 = true := by
  decide +kernel

theorem slice23_1_13 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 16420492838 = true := by
  decide +kernel

theorem overlap23_1 : sample 14 9 grid23.X 1 = 1389024 :=
  near_exact
    (partial_step (i := 0) (k := 14) (c := 8) (A := grid23.X)
      (partial_zero (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_sum (B := ((grid23.X ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_sum (B := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_1_0)
            (leaf slice23_1_8))
          (partial_sum (B := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_1_4)
            (leaf slice23_1_12))))
      (partial_zero (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_sum (B := ((grid23.X ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_sum (B := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_1_1)
            (leaf slice23_1_9))
          (partial_sum (B := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_1_5)
            (leaf slice23_1_13)))))
    (by decide) (by decide)

theorem slice23_2_0 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 722305602431 = true := by
  decide +kernel

theorem slice23_2_8 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 244792117126 = true := by
  decide +kernel

theorem slice23_2_2 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 70554124359 = true := by
  decide +kernel

theorem slice23_2_10 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 53612213267 = true := by
  decide +kernel

theorem slice23_2_1 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 23827956858 = true := by
  decide +kernel

theorem slice23_2_9 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 15254483549 = true := by
  decide +kernel

theorem slice23_2_3 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 28294523246 = true := by
  decide +kernel

theorem slice23_2_11 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 17235688141 = true := by
  decide +kernel

theorem overlap23_2 : sample 14 9 grid23.X 2 = 1620062 :=
  near_exact
    (partial_step (i := 1) (k := 14) (c := 8) (A := grid23.X)
      (partial_step (i := 0) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_zero (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_sum (B := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_2_0)
            (leaf slice23_2_8)))
        (partial_zero (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_sum (B := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_2_2)
            (leaf slice23_2_10))))
      (partial_step (i := 0) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_zero (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_sum (B := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_2_1)
            (leaf slice23_2_9)))
        (partial_zero (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_sum (B := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_2_3)
            (leaf slice23_2_11)))))
    (by decide) (by decide)

theorem slice23_3_0 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 1083377529828 = true := by
  decide +kernel

theorem slice23_3_4 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 157384808666 = true := by
  decide +kernel

theorem slice23_3_2 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 57934321611 = true := by
  decide +kernel

theorem slice23_3_6 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 64025266458 = true := by
  decide +kernel

theorem slice23_3_1 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 17740275410 = true := by
  decide +kernel

theorem slice23_3_5 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 19471382354 = true := by
  decide +kernel

theorem slice23_3_3 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 27835345190 = true := by
  decide +kernel

theorem slice23_3_7 : neat (blockDot 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 17236558288 = true := by
  decide +kernel

theorem overlap23_3 : sample 14 9 grid23.X 3 = 1801325 :=
  near_exact
    (partial_step (i := 2) (k := 14) (c := 8) (A := grid23.X)
      (partial_step (i := 1) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_step (i := 0) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_zero (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_3_0))
          (partial_zero (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_3_4)))
        (partial_step (i := 0) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_zero (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_3_2))
          (partial_zero (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_3_6))))
      (partial_step (i := 1) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_step (i := 0) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_zero (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_3_1))
          (partial_zero (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_3_5)))
        (partial_step (i := 0) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_zero (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_3_3))
          (partial_zero (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_3_7)))))
    (by decide) (by decide)

theorem slice23_4_0 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 2341257657383 = true := by
  decide +kernel

theorem slice23_4_8 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 367331705547 = true := by
  decide +kernel

theorem slice23_4_4 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 149159168968 = true := by
  decide +kernel

theorem slice23_4_12 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 159847800558 = true := by
  decide +kernel

theorem slice23_4_2 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 54399739968 = true := by
  decide +kernel

theorem slice23_4_10 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 55694828888 = true := by
  decide +kernel

theorem slice23_4_6 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 76293654624 = true := by
  decide +kernel

theorem slice23_4_14 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 49884964001 = true := by
  decide +kernel

theorem slice23_4_1 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 18163541720 = true := by
  decide +kernel

theorem slice23_4_9 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 15607565277 = true := by
  decide +kernel

theorem slice23_4_5 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 24116038822 = true := by
  decide +kernel

theorem slice23_4_13 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 14730035270 = true := by
  decide +kernel

theorem slice23_4_3 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 40910484586 = true := by
  decide +kernel

theorem slice23_4_11 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 15780605572 = true := by
  decide +kernel

theorem slice23_4_7 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 15471328454 = true := by
  decide +kernel

theorem slice23_4_15 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 17921581758 = true := by
  decide +kernel

theorem overlap23_4 : sample 14 9 grid23.X 4 = 1951912 :=
  near_exact
    (partial_step (i := 3) (k := 14) (c := 8) (A := grid23.X)
      (partial_step (i := 2) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_step (i := 1) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 0) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_4_0)
            (leaf slice23_4_8))
          (partial_step (i := 0) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_4_4)
            (leaf slice23_4_12)))
        (partial_step (i := 1) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 0) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_4_2)
            (leaf slice23_4_10))
          (partial_step (i := 0) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_4_6)
            (leaf slice23_4_14))))
      (partial_step (i := 2) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_step (i := 1) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 0) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_4_1)
            (leaf slice23_4_9))
          (partial_step (i := 0) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_4_5)
            (leaf slice23_4_13)))
        (partial_step (i := 1) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 0) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_4_3)
            (leaf slice23_4_11))
          (partial_step (i := 0) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_4_7)
            (leaf slice23_4_15)))))
    (by decide) (by decide)

theorem slice23_5_0 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 2058348995180 = true := by
  decide +kernel

theorem slice23_5_8 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) (-8642585381) = true := by
  decide +kernel

theorem slice23_5_4 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 1293074891 = true := by
  decide +kernel

theorem slice23_5_12 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) 30378041223 = true := by
  decide +kernel

theorem slice23_5_2 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 5445041663 = true := by
  decide +kernel

theorem slice23_5_10 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 12480396065 = true := by
  decide +kernel

theorem slice23_5_6 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 31611526639 = true := by
  decide +kernel

theorem slice23_5_14 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) (-2452272144) = true := by
  decide +kernel

theorem slice23_5_1 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 2850181663 = true := by
  decide +kernel

theorem slice23_5_9 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 2697252982 = true := by
  decide +kernel

theorem slice23_5_5 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 11129902602 = true := by
  decide +kernel

theorem slice23_5_13 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) (-1231482809) = true := by
  decide +kernel

theorem slice23_5_3 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 24004544100 = true := by
  decide +kernel

theorem slice23_5_11 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 174609145 = true := by
  decide +kernel

theorem slice23_5_7 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 586204491 = true := by
  decide +kernel

theorem slice23_5_15 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) 4231588691 = true := by
  decide +kernel

theorem overlap23_5 : sample 14 9 grid23.X 5 = 2076014 :=
  near_exact
    (partial_step (i := 4) (k := 14) (c := 8) (A := grid23.X)
      (partial_step (i := 3) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_step (i := 2) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 1) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_5_0)
            (leaf slice23_5_8))
          (partial_step (i := 1) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_5_4)
            (leaf slice23_5_12)))
        (partial_step (i := 2) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 1) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_5_2)
            (leaf slice23_5_10))
          (partial_step (i := 1) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_5_6)
            (leaf slice23_5_14))))
      (partial_step (i := 3) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_step (i := 2) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 1) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_5_1)
            (leaf slice23_5_9))
          (partial_step (i := 1) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_5_5)
            (leaf slice23_5_13)))
        (partial_step (i := 2) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 1) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_5_3)
            (leaf slice23_5_11))
          (partial_step (i := 1) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_5_7)
            (leaf slice23_5_15)))))
    (by decide) (by decide)

theorem slice23_6_0 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 2118073081740 = true := by
  decide +kernel

theorem slice23_6_8 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) (-28806588212) = true := by
  decide +kernel

theorem slice23_6_4 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) (-6545559514) = true := by
  decide +kernel

theorem slice23_6_12 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) 38823159529 = true := by
  decide +kernel

theorem slice23_6_2 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 1478817197 = true := by
  decide +kernel

theorem slice23_6_10 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) 16090806966 = true := by
  decide +kernel

theorem slice23_6_6 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) 29284231192 = true := by
  decide +kernel

theorem slice23_6_14 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) (-4119744594) = true := by
  decide +kernel

theorem slice23_6_1 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 1248972957 = true := by
  decide +kernel

theorem slice23_6_9 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) 3827299945 = true := by
  decide +kernel

theorem slice23_6_5 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) 9941881584 = true := by
  decide +kernel

theorem slice23_6_13 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) (-1613082026) = true := by
  decide +kernel

theorem slice23_6_3 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 22709016173 = true := by
  decide +kernel

theorem slice23_6_11 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) (-671510646) = true := by
  decide +kernel

theorem slice23_6_7 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) (-379479577) = true := by
  decide +kernel

theorem slice23_6_15 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) 5097038198 = true := by
  decide +kernel

theorem overlap23_6 : sample 14 9 grid23.X 6 = 2177481 :=
  near_exact
    (partial_step (i := 5) (k := 14) (c := 8) (A := grid23.X)
      (partial_step (i := 4) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_step (i := 3) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 2) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_6_0)
            (leaf slice23_6_8))
          (partial_step (i := 2) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_6_4)
            (leaf slice23_6_12)))
        (partial_step (i := 3) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 2) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_6_2)
            (leaf slice23_6_10))
          (partial_step (i := 2) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_6_6)
            (leaf slice23_6_14))))
      (partial_step (i := 4) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_step (i := 3) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 2) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_6_1)
            (leaf slice23_6_9))
          (partial_step (i := 2) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_6_5)
            (leaf slice23_6_13)))
        (partial_step (i := 3) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 2) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_6_3)
            (leaf slice23_6_11))
          (partial_step (i := 2) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_6_7)
            (leaf slice23_6_15)))))
    (by decide) (by decide)

theorem slice23_7_0 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 2170399455046 = true := by
  decide +kernel

theorem slice23_7_8 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) (-47164858300) = true := by
  decide +kernel

theorem slice23_7_4 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) (-15931872420) = true := by
  decide +kernel

theorem slice23_7_12 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) 37575097026 = true := by
  decide +kernel

theorem slice23_7_2 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) (-2629547202) = true := by
  decide +kernel

theorem slice23_7_10 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) 14755462132 = true := by
  decide +kernel

theorem slice23_7_6 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) 28179716168 = true := by
  decide +kernel

theorem slice23_7_14 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) (-6660140986) = true := by
  decide +kernel

theorem slice23_7_1 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) (-235080756) = true := by
  decide +kernel

theorem slice23_7_9 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) 3486363342 = true := by
  decide +kernel

theorem slice23_7_5 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) 9572922430 = true := by
  decide +kernel

theorem slice23_7_13 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) (-2277128818) = true := by
  decide +kernel

theorem slice23_7_3 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) 22073700631 = true := by
  decide +kernel

theorem slice23_7_11 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) (-1575224156) = true := by
  decide +kernel

theorem slice23_7_7 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) (-1332262099) = true := by
  decide +kernel

theorem slice23_7_15 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) 4790634388 = true := by
  decide +kernel

theorem overlap23_7 : sample 14 9 grid23.X 7 = 2258910 :=
  near_exact
    (partial_step (i := 6) (k := 14) (c := 8) (A := grid23.X)
      (partial_step (i := 5) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_step (i := 4) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 3) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_7_0)
            (leaf slice23_7_8))
          (partial_step (i := 3) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_7_4)
            (leaf slice23_7_12)))
        (partial_step (i := 4) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 3) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_7_2)
            (leaf slice23_7_10))
          (partial_step (i := 3) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_7_6)
            (leaf slice23_7_14))))
      (partial_step (i := 5) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_step (i := 4) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 3) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_7_1)
            (leaf slice23_7_9))
          (partial_step (i := 3) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_7_5)
            (leaf slice23_7_13)))
        (partial_step (i := 4) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 3) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_7_3)
            (leaf slice23_7_11))
          (partial_step (i := 3) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_7_7)
            (leaf slice23_7_15)))))
    (by decide) (by decide)

theorem slice23_8_0 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) 2218414839398 = true := by
  decide +kernel

theorem slice23_8_8 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) (-56068441421) = true := by
  decide +kernel

theorem slice23_8_4 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) (-19386064311) = true := by
  decide +kernel

theorem slice23_8_12 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) 38937590391 = true := by
  decide +kernel

theorem slice23_8_2 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) (-4400195685) = true := by
  decide +kernel

theorem slice23_8_10 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) 14967833114 = true := by
  decide +kernel

theorem slice23_8_6 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) 28161064031 = true := by
  decide +kernel

theorem slice23_8_14 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) (-7549048351) = true := by
  decide +kernel

theorem slice23_8_1 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) (-926900736) = true := by
  decide +kernel

theorem slice23_8_9 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) 3586563333 = true := by
  decide +kernel

theorem slice23_8_5 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) 9497891061 = true := by
  decide +kernel

theorem slice23_8_13 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) (-2483089398) = true := by
  decide +kernel

theorem slice23_8_3 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) 22034033649 = true := by
  decide +kernel

theorem slice23_8_11 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) (-1967261815) = true := by
  decide +kernel

theorem slice23_8_7 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) (-1722593381) = true := by
  decide +kernel

theorem slice23_8_15 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) 4861139192 = true := by
  decide +kernel

theorem overlap23_8 : sample 14 9 grid23.X 8 = 2322163 :=
  near_exact
    (partial_step (i := 7) (k := 14) (c := 8) (A := grid23.X)
      (partial_step (i := 6) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_step (i := 5) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 4) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_8_0)
            (leaf slice23_8_8))
          (partial_step (i := 4) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_8_4)
            (leaf slice23_8_12)))
        (partial_step (i := 5) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 4) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_8_2)
            (leaf slice23_8_10))
          (partial_step (i := 4) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_8_6)
            (leaf slice23_8_14))))
      (partial_step (i := 6) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_step (i := 5) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 4) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_8_1)
            (leaf slice23_8_9))
          (partial_step (i := 4) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_8_5)
            (leaf slice23_8_13)))
        (partial_step (i := 5) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 4) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_8_3)
            (leaf slice23_8_11))
          (partial_step (i := 4) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_8_7)
            (leaf slice23_8_15)))))
    (by decide) (by decide)

theorem slice23_9_0 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) 2255515880020 = true := by
  decide +kernel

theorem slice23_9_8 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) (-61211729441) = true := by
  decide +kernel

theorem slice23_9_4 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) (-21780476218) = true := by
  decide +kernel

theorem slice23_9_12 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) 39670431923 = true := by
  decide +kernel

theorem slice23_9_2 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) (-5601893450) = true := by
  decide +kernel

theorem slice23_9_10 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) 15001222230 = true := by
  decide +kernel

theorem slice23_9_6 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) 28313141423 = true := by
  decide +kernel

theorem slice23_9_14 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) (-8163250883) = true := by
  decide +kernel

theorem slice23_9_1 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) (-1399171836) = true := by
  decide +kernel

theorem slice23_9_9 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) 3610284742 = true := by
  decide +kernel

theorem slice23_9_5 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) 9519512706 = true := by
  decide +kernel

theorem slice23_9_13 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) (-2627854234) = true := by
  decide +kernel

theorem slice23_9_3 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) 22112116582 = true := by
  decide +kernel

theorem slice23_9_11 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) (-2210448283) = true := by
  decide +kernel

theorem slice23_9_7 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) (-1985836538) = true := by
  decide +kernel

theorem slice23_9_15 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) 4895387766 = true := by
  decide +kernel

theorem overlap23_9 : sample 14 9 grid23.X 9 = 2368563 :=
  near_exact
    (partial_step (i := 8) (k := 14) (c := 8) (A := grid23.X)
      (partial_step (i := 7) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_step (i := 6) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 5) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_9_0)
            (leaf slice23_9_8))
          (partial_step (i := 5) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_9_4)
            (leaf slice23_9_12)))
        (partial_step (i := 6) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 5) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_9_2)
            (leaf slice23_9_10))
          (partial_step (i := 5) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_9_6)
            (leaf slice23_9_14))))
      (partial_step (i := 7) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_step (i := 6) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 5) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_9_1)
            (leaf slice23_9_9))
          (partial_step (i := 5) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_9_5)
            (leaf slice23_9_13)))
        (partial_step (i := 6) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 5) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_9_3)
            (leaf slice23_9_11))
          (partial_step (i := 5) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_9_7)
            (leaf slice23_9_15)))))
    (by decide) (by decide)

theorem slice23_10_0 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) 2279895036990 = true := by
  decide +kernel

theorem slice23_10_8 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) (-64410365903) = true := by
  decide +kernel

theorem slice23_10_4 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) (-23229779395) = true := by
  decide +kernel

theorem slice23_10_12 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) 40301277430 = true := by
  decide +kernel

theorem slice23_10_2 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) (-6349460621) = true := by
  decide +kernel

theorem slice23_10_10 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) 15102287822 = true := by
  decide +kernel

theorem slice23_10_6 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) 28470426456 = true := by
  decide +kernel

theorem slice23_10_14 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) (-8543326475) = true := by
  decide +kernel

theorem slice23_10_1 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) (-1700783077) = true := by
  decide +kernel

theorem slice23_10_9 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) 3647953377 = true := by
  decide +kernel

theorem slice23_10_5 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) 9549552851 = true := by
  decide +kernel

theorem slice23_10_13 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) (-2717129992) = true := by
  decide +kernel

theorem slice23_10_3 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) 22191662535 = true := by
  decide +kernel

theorem slice23_10_11 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) (-2359469637) = true := by
  decide +kernel

theorem slice23_10_7 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) (-2150612341) = true := by
  decide +kernel

theorem slice23_10_15 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) 4938389490 = true := by
  decide +kernel

theorem overlap23_10 : sample 14 9 grid23.X 10 = 2399022 :=
  near_exact
    (partial_step (i := 9) (k := 14) (c := 8) (A := grid23.X)
      (partial_step (i := 8) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_step (i := 7) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 6) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_10_0)
            (leaf slice23_10_8))
          (partial_step (i := 6) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_10_4)
            (leaf slice23_10_12)))
        (partial_step (i := 7) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 6) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_10_2)
            (leaf slice23_10_10))
          (partial_step (i := 6) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_10_6)
            (leaf slice23_10_14))))
      (partial_step (i := 8) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_step (i := 7) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 6) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_10_1)
            (leaf slice23_10_9))
          (partial_step (i := 6) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_10_5)
            (leaf slice23_10_13)))
        (partial_step (i := 7) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 6) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_10_3)
            (leaf slice23_10_11))
          (partial_step (i := 6) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_10_7)
            (leaf slice23_10_15)))))
    (by decide) (by decide)

theorem slice23_11_0 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 7) 2290968447832 = true := by
  decide +kernel

theorem slice23_11_8 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 7) (-66413915766) = true := by
  decide +kernel

theorem slice23_11_4 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 7) (-24184038111) = true := by
  decide +kernel

theorem slice23_11_12 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 7) 40678442740 = true := by
  decide +kernel

theorem slice23_11_2 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 7) (-6850961238) = true := by
  decide +kernel

theorem slice23_11_10 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 7) 15154455065 = true := by
  decide +kernel

theorem slice23_11_6 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 7) 28540864357 = true := by
  decide +kernel

theorem slice23_11_14 : neat (total 14 5 ((((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 7) (-8794398755) = true := by
  decide +kernel

theorem slice23_11_1 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 7) (-1906519182) = true := by
  decide +kernel

theorem slice23_11_9 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 7) 3669481304 = true := by
  decide +kernel

theorem slice23_11_5 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 7) 9557813574 = true := by
  decide +kernel

theorem slice23_11_13 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 7) (-2775963835) = true := by
  decide +kernel

theorem slice23_11_3 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 7) 22207107680 = true := by
  decide +kernel

theorem slice23_11_11 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 7) (-2456024471) = true := by
  decide +kernel

theorem slice23_11_7 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 7) (-2260834784) = true := by
  decide +kernel

theorem slice23_11_15 : neat (total 14 5 ((((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 7) 4962610685 = true := by
  decide +kernel

theorem overlap23_11 : sample 14 9 grid23.X 11 = 2414113 :=
  near_exact
    (partial_step (i := 10) (k := 14) (c := 8) (A := grid23.X)
      (partial_step (i := 9) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inl))
        (partial_step (i := 8) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 7) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_11_0)
            (leaf slice23_11_8))
          (partial_step (i := 7) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_11_4)
            (leaf slice23_11_12)))
        (partial_step (i := 8) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 7) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_11_2)
            (leaf slice23_11_10))
          (partial_step (i := 7) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_11_6)
            (leaf slice23_11_14))))
      (partial_step (i := 9) (k := 14) (c := 7) (A := (grid23.X ∘ Sum.inr))
        (partial_step (i := 8) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 7) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (leaf slice23_11_1)
            (leaf slice23_11_9))
          (partial_step (i := 7) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (leaf slice23_11_5)
            (leaf slice23_11_13)))
        (partial_step (i := 8) (k := 14) (c := 6) (A := ((grid23.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 7) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (leaf slice23_11_3)
            (leaf slice23_11_11))
          (partial_step (i := 7) (k := 14) (c := 5) (A := (((grid23.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (leaf slice23_11_7)
            (leaf slice23_11_15)))))
    (by decide) (by decide)

end
end Theory.KitaevCut.RiseBits
