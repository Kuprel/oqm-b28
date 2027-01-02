import RiseBitsSlice
import CutReachN25

/-!
# Local overlaps on 25 free bits, checked in groups of 524288 entries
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

theorem slice25_R_0 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_32 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_16 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_48 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_8 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_40 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_24 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_56 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_4 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_36 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_20 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_52 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_12 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_44 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_28 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_60 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_2 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_34 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_18 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_50 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_10 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_42 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_26 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_58 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_6 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_38 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_22 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_54 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_14 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_46 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_30 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_62 : fits 14 5 ((((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_1 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_33 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_17 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_49 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_9 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_41 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_25 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_57 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_5 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_37 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_21 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_53 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_13 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_45 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_29 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_61 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_3 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_35 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_19 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_51 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_11 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_43 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_27 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_59 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_7 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_39 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_23 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_55 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_15 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_47 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) = true := by
  decide +kernel

theorem slice25_R_31 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) = true := by
  decide +kernel

theorem slice25_R_63 : fits 14 5 ((((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) = true := by
  decide +kernel

theorem radius25 : fits 14 11 grid25.Z = true :=
    (part_size (k := 14) (c := 10) (A := grid25.Z)
      (part_size (k := 14) (c := 9) (A := (grid25.Z ∘ Sum.inl))
        (part_size (k := 14) (c := 8) (A := ((grid25.Z ∘ Sum.inl) ∘ Sum.inl))
          (part_size (k := 14) (c := 7) (A := (((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                slice25_R_0
                slice25_R_32)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                slice25_R_16
                slice25_R_48))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                slice25_R_8
                slice25_R_40)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                slice25_R_24
                slice25_R_56)))
          (part_size (k := 14) (c := 7) (A := (((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                slice25_R_4
                slice25_R_36)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                slice25_R_20
                slice25_R_52))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                slice25_R_12
                slice25_R_44)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                slice25_R_28
                slice25_R_60))))
        (part_size (k := 14) (c := 8) (A := ((grid25.Z ∘ Sum.inl) ∘ Sum.inr))
          (part_size (k := 14) (c := 7) (A := (((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                slice25_R_2
                slice25_R_34)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                slice25_R_18
                slice25_R_50))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                slice25_R_10
                slice25_R_42)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                slice25_R_26
                slice25_R_58)))
          (part_size (k := 14) (c := 7) (A := (((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                slice25_R_6
                slice25_R_38)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                slice25_R_22
                slice25_R_54))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                slice25_R_14
                slice25_R_46)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                slice25_R_30
                slice25_R_62)))))
      (part_size (k := 14) (c := 9) (A := (grid25.Z ∘ Sum.inr))
        (part_size (k := 14) (c := 8) (A := ((grid25.Z ∘ Sum.inr) ∘ Sum.inl))
          (part_size (k := 14) (c := 7) (A := (((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                slice25_R_1
                slice25_R_33)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                slice25_R_17
                slice25_R_49))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                slice25_R_9
                slice25_R_41)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                slice25_R_25
                slice25_R_57)))
          (part_size (k := 14) (c := 7) (A := (((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                slice25_R_5
                slice25_R_37)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                slice25_R_21
                slice25_R_53))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                slice25_R_13
                slice25_R_45)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                slice25_R_29
                slice25_R_61))))
        (part_size (k := 14) (c := 8) (A := ((grid25.Z ∘ Sum.inr) ∘ Sum.inr))
          (part_size (k := 14) (c := 7) (A := (((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                slice25_R_3
                slice25_R_35)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                slice25_R_19
                slice25_R_51))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                slice25_R_11
                slice25_R_43)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                slice25_R_27
                slice25_R_59)))
          (part_size (k := 14) (c := 7) (A := (((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                slice25_R_7
                slice25_R_39)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                slice25_R_23
                slice25_R_55))
            (part_size (k := 14) (c := 6) (A := ((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                slice25_R_15
                slice25_R_47)
              (part_size (k := 14) (c := 5) (A := (((((grid25.Z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                slice25_R_31
                slice25_R_63))))))

theorem slice25_0_0 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 199302069642 = true := by
  decide +kernel

theorem slice25_0_32 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 42716097759 = true := by
  decide +kernel

theorem slice25_0_16 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 31292917800 = true := by
  decide +kernel

theorem slice25_0_48 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 26605734549 = true := by
  decide +kernel

theorem slice25_0_8 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 27669445154 = true := by
  decide +kernel

theorem slice25_0_40 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 16517663060 = true := by
  decide +kernel

theorem slice25_0_24 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 19896821797 = true := by
  decide +kernel

theorem slice25_0_56 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 16820001672 = true := by
  decide +kernel

theorem slice25_0_4 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 31476617486 = true := by
  decide +kernel

theorem slice25_0_36 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 12253563046 = true := by
  decide +kernel

theorem slice25_0_20 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 13725733677 = true := by
  decide +kernel

theorem slice25_0_52 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 9925909135 = true := by
  decide +kernel

theorem slice25_0_12 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 17686067528 = true := by
  decide +kernel

theorem slice25_0_44 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 10074836172 = true := by
  decide +kernel

theorem slice25_0_28 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 13559610322 = true := by
  decide +kernel

theorem slice25_0_60 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 10399752839 = true := by
  decide +kernel

theorem slice25_0_2 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 31898735503 = true := by
  decide +kernel

theorem slice25_0_34 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 9541571767 = true := by
  decide +kernel

theorem slice25_0_18 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 8973618450 = true := by
  decide +kernel

theorem slice25_0_50 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 7178051190 = true := by
  decide +kernel

theorem slice25_0_10 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 12229883959 = true := by
  decide +kernel

theorem slice25_0_42 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 6300866100 = true := by
  decide +kernel

theorem slice25_0_26 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 7200014388 = true := by
  decide +kernel

theorem slice25_0_58 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 6407839950 = true := by
  decide +kernel

theorem slice25_0_6 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 18204142032 = true := by
  decide +kernel

theorem slice25_0_38 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 6922457618 = true := by
  decide +kernel

theorem slice25_0_22 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 7831757128 = true := by
  decide +kernel

theorem slice25_0_54 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 5807102378 = true := by
  decide +kernel

theorem slice25_0_14 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 12016547984 = true := by
  decide +kernel

theorem slice25_0_46 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 6103012431 = true := by
  decide +kernel

theorem slice25_0_30 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 7868841706 = true := by
  decide +kernel

theorem slice25_0_62 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 6168494622 = true := by
  decide +kernel

theorem overlap25_0 : sample 14 11 grid25.X 0 = 1259948 :=
  near_exact
    (partial_zero (k := 14) (c := 10) (A := grid25.X)
      (partial_sum (B := (grid25.X ∘ Sum.inr)) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_sum (B := ((grid25.X ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_sum (B := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_0_0)
                (leaf slice25_0_32))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_0_16)
                (leaf slice25_0_48)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_0_8)
                (leaf slice25_0_40))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_0_24)
                (leaf slice25_0_56))))
          (partial_sum (B := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_0_4)
                (leaf slice25_0_36))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_0_20)
                (leaf slice25_0_52)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_0_12)
                (leaf slice25_0_44))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_0_28)
                (leaf slice25_0_60)))))
        (partial_sum (B := ((grid25.X ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_sum (B := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_0_2)
                (leaf slice25_0_34))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_0_18)
                (leaf slice25_0_50)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_0_10)
                (leaf slice25_0_42))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_0_26)
                (leaf slice25_0_58))))
          (partial_sum (B := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_0_6)
                (leaf slice25_0_38))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_0_22)
                (leaf slice25_0_54)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_0_14)
                (leaf slice25_0_46))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_0_30)
                (leaf slice25_0_62)))))))
    (by decide) (by decide)

theorem slice25_1_0 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 317059526480 = true := by
  decide +kernel

theorem slice25_1_32 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 74417652754 = true := by
  decide +kernel

theorem slice25_1_16 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 56671823734 = true := by
  decide +kernel

theorem slice25_1_48 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 47420491879 = true := by
  decide +kernel

theorem slice25_1_8 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 55759263839 = true := by
  decide +kernel

theorem slice25_1_40 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 30858048296 = true := by
  decide +kernel

theorem slice25_1_24 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 36199759470 = true := by
  decide +kernel

theorem slice25_1_56 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 31046986818 = true := by
  decide +kernel

theorem slice25_1_4 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 54090798191 = true := by
  decide +kernel

theorem slice25_1_36 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 21581425240 = true := by
  decide +kernel

theorem slice25_1_20 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 24964272816 = true := by
  decide +kernel

theorem slice25_1_52 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 18279399857 = true := by
  decide +kernel

theorem slice25_1_12 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 33985064641 = true := by
  decide +kernel

theorem slice25_1_44 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 18440440809 = true := by
  decide +kernel

theorem slice25_1_28 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 24210871434 = true := by
  decide +kernel

theorem slice25_1_60 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 18922165326 = true := by
  decide +kernel

theorem slice25_1_1 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 19991449199 = true := by
  decide +kernel

theorem slice25_1_33 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 5471925106 = true := by
  decide +kernel

theorem slice25_1_17 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 4950772481 = true := by
  decide +kernel

theorem slice25_1_49 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 4026260068 = true := by
  decide +kernel

theorem slice25_1_9 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 6058615108 = true := by
  decide +kernel

theorem slice25_1_41 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 3371542868 = true := by
  decide +kernel

theorem slice25_1_25 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 3956226270 = true := by
  decide +kernel

theorem slice25_1_57 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3470708351 = true := by
  decide +kernel

theorem slice25_1_5 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 10595565743 = true := by
  decide +kernel

theorem slice25_1_37 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 3930446540 = true := by
  decide +kernel

theorem slice25_1_21 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 4305632022 = true := by
  decide +kernel

theorem slice25_1_53 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 3152359658 = true := by
  decide +kernel

theorem slice25_1_13 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 6249986197 = true := by
  decide +kernel

theorem slice25_1_45 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 3334472567 = true := by
  decide +kernel

theorem slice25_1_29 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 4407259588 = true := by
  decide +kernel

theorem slice25_1_61 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3390259367 = true := by
  decide +kernel

theorem overlap25_1 : sample 14 11 grid25.X 1 = 1474846 :=
  near_exact
    (partial_step (i := 0) (k := 14) (c := 10) (A := grid25.X)
      (partial_zero (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_sum (B := ((grid25.X ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_sum (B := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_1_0)
                (leaf slice25_1_32))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_1_16)
                (leaf slice25_1_48)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_1_8)
                (leaf slice25_1_40))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_1_24)
                (leaf slice25_1_56))))
          (partial_sum (B := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_1_4)
                (leaf slice25_1_36))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_1_20)
                (leaf slice25_1_52)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_1_12)
                (leaf slice25_1_44))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_1_28)
                (leaf slice25_1_60))))))
      (partial_zero (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_sum (B := ((grid25.X ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_sum (B := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_1_1)
                (leaf slice25_1_33))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_1_17)
                (leaf slice25_1_49)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_1_9)
                (leaf slice25_1_41))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_1_25)
                (leaf slice25_1_57))))
          (partial_sum (B := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_1_5)
                (leaf slice25_1_37))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_1_21)
                (leaf slice25_1_53)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_1_13)
                (leaf slice25_1_45))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_1_29)
                (leaf slice25_1_61)))))))
    (by decide) (by decide)

theorem slice25_2_0 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 463948143559 = true := by
  decide +kernel

theorem slice25_2_32 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 122819779095 = true := by
  decide +kernel

theorem slice25_2_16 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 102438004629 = true := by
  decide +kernel

theorem slice25_2_48 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 79982067194 = true := by
  decide +kernel

theorem slice25_2_8 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 90683312122 = true := by
  decide +kernel

theorem slice25_2_40 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 52493309899 = true := by
  decide +kernel

theorem slice25_2_24 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 63746218048 = true := by
  decide +kernel

theorem slice25_2_56 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 52268882806 = true := by
  decide +kernel

theorem slice25_2_2 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 36680533835 = true := by
  decide +kernel

theorem slice25_2_34 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 13062428207 = true := by
  decide +kernel

theorem slice25_2_18 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 13767670046 = true := by
  decide +kernel

theorem slice25_2_50 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 10830652661 = true := by
  decide +kernel

theorem slice25_2_10 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 20902076618 = true := by
  decide +kernel

theorem slice25_2_42 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 10836382778 = true := by
  decide +kernel

theorem slice25_2_26 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 13738068249 = true := by
  decide +kernel

theorem slice25_2_58 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 11239913128 = true := by
  decide +kernel

theorem slice25_2_1 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 13355791164 = true := by
  decide +kernel

theorem slice25_2_33 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 4252389593 = true := by
  decide +kernel

theorem slice25_2_17 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 4173203440 = true := by
  decide +kernel

theorem slice25_2_49 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 3297678514 = true := by
  decide +kernel

theorem slice25_2_9 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 5393278879 = true := by
  decide +kernel

theorem slice25_2_41 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 3168602689 = true := by
  decide +kernel

theorem slice25_2_25 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 4228889014 = true := by
  decide +kernel

theorem slice25_2_57 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3346391417 = true := by
  decide +kernel

theorem slice25_2_3 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)) 15805998495 = true := by
  decide +kernel

theorem slice25_2_35 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 5055880770 = true := by
  decide +kernel

theorem slice25_2_19 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 5101337001 = true := by
  decide +kernel

theorem slice25_2_51 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 3848678790 = true := by
  decide +kernel

theorem slice25_2_11 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 7030989608 = true := by
  decide +kernel

theorem slice25_2_43 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 3548628439 = true := by
  decide +kernel

theorem slice25_2_27 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 4116136799 = true := by
  decide +kernel

theorem slice25_2_59 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3516270993 = true := by
  decide +kernel

theorem overlap25_2 : sample 14 11 grid25.X 2 = 1724490 :=
  near_exact
    (partial_step (i := 1) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 0) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_zero (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_sum (B := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_2_0)
                (leaf slice25_2_32))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_2_16)
                (leaf slice25_2_48)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_2_8)
                (leaf slice25_2_40))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_2_24)
                (leaf slice25_2_56)))))
        (partial_zero (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_sum (B := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_2_2)
                (leaf slice25_2_34))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_2_18)
                (leaf slice25_2_50)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_2_10)
                (leaf slice25_2_42))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_2_26)
                (leaf slice25_2_58))))))
      (partial_step (i := 0) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_zero (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_sum (B := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_2_1)
                (leaf slice25_2_33))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_2_17)
                (leaf slice25_2_49)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_2_9)
                (leaf slice25_2_41))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_2_25)
                (leaf slice25_2_57)))))
        (partial_zero (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_sum (B := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_2_3)
                (leaf slice25_2_35))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_2_19)
                (leaf slice25_2_51)))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_2_11)
                (leaf slice25_2_43))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_2_27)
                (leaf slice25_2_59)))))))
    (by decide) (by decide)

theorem slice25_3_0 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 656192321623 = true := by
  decide +kernel

theorem slice25_3_32 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 204409070355 = true := by
  decide +kernel

theorem slice25_3_16 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 162131999743 = true := by
  decide +kernel

theorem slice25_3_48 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 132177801413 = true := by
  decide +kernel

theorem slice25_3_4 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 63071386004 = true := by
  decide +kernel

theorem slice25_3_36 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 31431520843 = true := by
  decide +kernel

theorem slice25_3_20 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 40302940819 = true := by
  decide +kernel

theorem slice25_3_52 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 31603534604 = true := by
  decide +kernel

theorem slice25_3_2 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 26192670099 = true := by
  decide +kernel

theorem slice25_3_34 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 11171112964 = true := by
  decide +kernel

theorem slice25_3_18 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 12639127225 = true := by
  decide +kernel

theorem slice25_3_50 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 11130083447 = true := by
  decide +kernel

theorem slice25_3_6 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 29062791334 = true := by
  decide +kernel

theorem slice25_3_38 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 12655329134 = true := by
  decide +kernel

theorem slice25_3_22 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 14997178474 = true := by
  decide +kernel

theorem slice25_3_54 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 10919316873 = true := by
  decide +kernel

theorem slice25_3_1 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 8045783319 = true := by
  decide +kernel

theorem slice25_3_33 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 3422435186 = true := by
  decide +kernel

theorem slice25_3_17 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 3831714093 = true := by
  decide +kernel

theorem slice25_3_49 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3383519713 = true := by
  decide +kernel

theorem slice25_3_5 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 8778491832 = true := by
  decide +kernel

theorem slice25_3_37 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 3924994391 = true := by
  decide +kernel

theorem slice25_3_21 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 4618710842 = true := by
  decide +kernel

theorem slice25_3_53 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3257512726 = true := by
  decide +kernel

theorem slice25_3_3 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 14711779637 = true := by
  decide +kernel

theorem slice25_3_35 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 5372635809 = true := by
  decide +kernel

theorem slice25_3_19 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 5112362571 = true := by
  decide +kernel

theorem slice25_3_51 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 4122978307 = true := by
  decide +kernel

theorem slice25_3_7 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl)) 7496532151 = true := by
  decide +kernel

theorem slice25_3_39 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 3335796555 = true := by
  decide +kernel

theorem slice25_3_23 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 4109168021 = true := by
  decide +kernel

theorem slice25_3_55 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3276404679 = true := by
  decide +kernel

theorem overlap25_3 : sample 14 11 grid25.X 3 = 1922610 :=
  near_exact
    (partial_step (i := 2) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 1) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_step (i := 0) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_zero (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_3_0)
                (leaf slice25_3_32))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_3_16)
                (leaf slice25_3_48))))
          (partial_zero (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_3_4)
                (leaf slice25_3_36))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_3_20)
                (leaf slice25_3_52)))))
        (partial_step (i := 0) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_zero (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_3_2)
                (leaf slice25_3_34))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_3_18)
                (leaf slice25_3_50))))
          (partial_zero (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_sum (B := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_3_6)
                (leaf slice25_3_38))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_3_22)
                (leaf slice25_3_54))))))
      (partial_step (i := 1) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_step (i := 0) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_zero (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_3_1)
                (leaf slice25_3_33))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_3_17)
                (leaf slice25_3_49))))
          (partial_zero (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_3_5)
                (leaf slice25_3_37))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_3_21)
                (leaf slice25_3_53)))))
        (partial_step (i := 0) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_zero (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_3_3)
                (leaf slice25_3_35))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_3_19)
                (leaf slice25_3_51))))
          (partial_zero (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_sum (B := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_3_7)
                (leaf slice25_3_39))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_3_23)
                (leaf slice25_3_55)))))))
    (by decide) (by decide)

theorem slice25_4_0 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 929530316943 = true := by
  decide +kernel

theorem slice25_4_32 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 321749149937 = true := by
  decide +kernel

theorem slice25_4_8 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 110611811790 = true := by
  decide +kernel

theorem slice25_4_40 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 83978052668 = true := by
  decide +kernel

theorem slice25_4_4 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 48303657123 = true := by
  decide +kernel

theorem slice25_4_36 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 30506850052 = true := by
  decide +kernel

theorem slice25_4_12 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 51961720653 = true := by
  decide +kernel

theorem slice25_4_44 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 32637056493 = true := by
  decide +kernel

theorem slice25_4_2 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 17696167908 = true := by
  decide +kernel

theorem slice25_4_34 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 10950063945 = true := by
  decide +kernel

theorem slice25_4_10 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 18068436219 = true := by
  decide +kernel

theorem slice25_4_42 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 11396399954 = true := by
  decide +kernel

theorem slice25_4_6 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 27345225018 = true := by
  decide +kernel

theorem slice25_4_38 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 12911477305 = true := by
  decide +kernel

theorem slice25_4_14 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 15702218774 = true := by
  decide +kernel

theorem slice25_4_46 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 10688324029 = true := by
  decide +kernel

theorem slice25_4_1 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 6014492242 = true := by
  decide +kernel

theorem slice25_4_33 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 3523958533 = true := by
  decide +kernel

theorem slice25_4_9 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 4946495543 = true := by
  decide +kernel

theorem slice25_4_41 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3302389745 = true := by
  decide +kernel

theorem slice25_4_5 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 8749440910 = true := by
  decide +kernel

theorem slice25_4_37 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 3977395130 = true := by
  decide +kernel

theorem slice25_4_13 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 4590361865 = true := by
  decide +kernel

theorem slice25_4_45 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3208845841 = true := by
  decide +kernel

theorem slice25_4_3 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 15262423524 = true := by
  decide +kernel

theorem slice25_4_35 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 6249506474 = true := by
  decide +kernel

theorem slice25_4_11 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 4782913874 = true := by
  decide +kernel

theorem slice25_4_43 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3542263348 = true := by
  decide +kernel

theorem slice25_4_7 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) 5058095914 = true := by
  decide +kernel

theorem slice25_4_39 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 3110348671 = true := by
  decide +kernel

theorem slice25_4_15 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl)) 5963240763 = true := by
  decide +kernel

theorem slice25_4_47 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3521007343 = true := by
  decide +kernel

theorem overlap25_4 : sample 14 11 grid25.X 4 = 2089125 :=
  near_exact
    (partial_step (i := 3) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 2) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_step (i := 1) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 0) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_4_0)
                (leaf slice25_4_32)))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_4_8)
                (leaf slice25_4_40))))
          (partial_step (i := 0) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_4_4)
                (leaf slice25_4_36)))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_4_12)
                (leaf slice25_4_44)))))
        (partial_step (i := 1) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 0) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_4_2)
                (leaf slice25_4_34)))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_4_10)
                (leaf slice25_4_42))))
          (partial_step (i := 0) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_4_6)
                (leaf slice25_4_38)))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_4_14)
                (leaf slice25_4_46))))))
      (partial_step (i := 2) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_step (i := 1) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 0) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_4_1)
                (leaf slice25_4_33)))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_4_9)
                (leaf slice25_4_41))))
          (partial_step (i := 0) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_4_5)
                (leaf slice25_4_37)))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_4_13)
                (leaf slice25_4_45)))))
        (partial_step (i := 1) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 0) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_4_3)
                (leaf slice25_4_35)))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_4_11)
                (leaf slice25_4_43))))
          (partial_step (i := 0) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_4_7)
                (leaf slice25_4_39)))
            (partial_zero (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_sum (B := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_4_15)
                (leaf slice25_4_47)))))))
    (by decide) (by decide)

theorem slice25_5_0 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 1322329918228 = true := by
  decide +kernel

theorem slice25_5_16 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 217020869361 = true := by
  decide +kernel

theorem slice25_5_8 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 93126160675 = true := by
  decide +kernel

theorem slice25_5_24 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 97908217860 = true := by
  decide +kernel

theorem slice25_5_4 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 37673752900 = true := by
  decide +kernel

theorem slice25_5_20 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 37192277876 = true := by
  decide +kernel

theorem slice25_5_12 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 49582754617 = true := by
  decide +kernel

theorem slice25_5_28 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 33584232563 = true := by
  decide +kernel

theorem slice25_5_2 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 15033237673 = true := by
  decide +kernel

theorem slice25_5_18 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 12265300922 = true := by
  decide +kernel

theorem slice25_5_10 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 17940896707 = true := by
  decide +kernel

theorem slice25_5_26 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 11377002069 = true := by
  decide +kernel

theorem slice25_5_6 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 28552867074 = true := by
  decide +kernel

theorem slice25_5_22 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 11923338432 = true := by
  decide +kernel

theorem slice25_5_14 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 12101317391 = true := by
  decide +kernel

theorem slice25_5_30 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 13437250810 = true := by
  decide +kernel

theorem slice25_5_1 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 5263863131 = true := by
  decide +kernel

theorem slice25_5_17 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 3804986130 = true := by
  decide +kernel

theorem slice25_5_9 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 4795827990 = true := by
  decide +kernel

theorem slice25_5_25 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3381474223 = true := by
  decide +kernel

theorem slice25_5_5 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 9413371915 = true := by
  decide +kernel

theorem slice25_5_21 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 3548990839 = true := by
  decide +kernel

theorem slice25_5_13 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 3468116540 = true := by
  decide +kernel

theorem slice25_5_29 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 4130271006 = true := by
  decide +kernel

theorem slice25_5_3 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 17771042574 = true := by
  decide +kernel

theorem slice25_5_19 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 5163711748 = true := by
  decide +kernel

theorem slice25_5_11 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 4113436948 = true := by
  decide +kernel

theorem slice25_5_27 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 4032545359 = true := by
  decide +kernel

theorem slice25_5_7 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr)) 4012781323 = true := by
  decide +kernel

theorem slice25_5_23 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) 3725703065 = true := by
  decide +kernel

theorem slice25_5_15 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)) 5788128919 = true := by
  decide +kernel

theorem slice25_5_31 : neat (blockDot 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) 3555683990 = true := by
  decide +kernel

theorem overlap25_5 : sample 14 11 grid25.X 5 = 2228400 :=
  near_exact
    (partial_step (i := 4) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 3) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_step (i := 2) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 1) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_5_0))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_5_16)))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_5_8))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_5_24))))
          (partial_step (i := 1) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_5_4))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_5_20)))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_5_12))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_5_28)))))
        (partial_step (i := 2) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 1) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_5_2))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_5_18)))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_5_10))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_5_26))))
          (partial_step (i := 1) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_5_6))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_5_22)))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_5_14))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_5_30))))))
      (partial_step (i := 3) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_step (i := 2) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 1) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_5_1))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_5_17)))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_5_9))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_5_25))))
          (partial_step (i := 1) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_5_5))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_5_21)))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_5_13))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_5_29)))))
        (partial_step (i := 2) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 1) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_5_3))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_5_19)))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_5_11))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_5_27))))
          (partial_step (i := 1) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_5_7))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_5_23)))
            (partial_step (i := 0) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_5_15))
              (partial_zero (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_5_31)))))))
    (by decide) (by decide)

theorem slice25_6_0 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 2744132988889 = true := by
  decide +kernel

theorem slice25_6_32 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 468927623629 = true := by
  decide +kernel

theorem slice25_6_16 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 209296208749 = true := by
  decide +kernel

theorem slice25_6_48 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 216785787169 = true := by
  decide +kernel

theorem slice25_6_8 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 90366780665 = true := by
  decide +kernel

theorem slice25_6_40 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 86543500832 = true := by
  decide +kernel

theorem slice25_6_24 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 113505544290 = true := by
  decide +kernel

theorem slice25_6_56 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 78709618262 = true := by
  decide +kernel

theorem slice25_6_4 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 40249359806 = true := by
  decide +kernel

theorem slice25_6_36 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 31638056136 = true := by
  decide +kernel

theorem slice25_6_20 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 44859757999 = true := by
  decide +kernel

theorem slice25_6_52 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 29056444149 = true := by
  decide +kernel

theorem slice25_6_12 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 68824928526 = true := by
  decide +kernel

theorem slice25_6_44 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 30189724783 = true := by
  decide +kernel

theorem slice25_6_28 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 31253878791 = true := by
  decide +kernel

theorem slice25_6_60 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 33712368324 = true := by
  decide +kernel

theorem slice25_6_2 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 17019749221 = true := by
  decide +kernel

theorem slice25_6_34 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 11649373236 = true := by
  decide +kernel

theorem slice25_6_18 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 14124179688 = true := by
  decide +kernel

theorem slice25_6_50 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 10172064787 = true := by
  decide +kernel

theorem slice25_6_10 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 25820554813 = true := by
  decide +kernel

theorem slice25_6_42 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 10369725268 = true := by
  decide +kernel

theorem slice25_6_26 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 10285934778 = true := by
  decide +kernel

theorem slice25_6_58 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 11865088386 = true := by
  decide +kernel

theorem slice25_6_6 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 45692155239 = true := by
  decide +kernel

theorem slice25_6_38 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 14286294581 = true := by
  decide +kernel

theorem slice25_6_22 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 11932619258 = true := by
  decide +kernel

theorem slice25_6_54 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 11403301185 = true := by
  decide +kernel

theorem slice25_6_14 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 12157769911 = true := by
  decide +kernel

theorem slice25_6_46 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 10779492021 = true := by
  decide +kernel

theorem slice25_6_30 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 16103146955 = true := by
  decide +kernel

theorem slice25_6_62 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 10291270279 = true := by
  decide +kernel

theorem slice25_6_1 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 6255125160 = true := by
  decide +kernel

theorem slice25_6_33 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 3849470081 = true := by
  decide +kernel

theorem slice25_6_17 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 4344973785 = true := by
  decide +kernel

theorem slice25_6_49 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 3196427055 = true := by
  decide +kernel

theorem slice25_6_9 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 6595036438 = true := by
  decide +kernel

theorem slice25_6_41 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 2953801087 = true := by
  decide +kernel

theorem slice25_6_25 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 3088753496 = true := by
  decide +kernel

theorem slice25_6_57 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 3494130405 = true := by
  decide +kernel

theorem slice25_6_5 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 15321718572 = true := by
  decide +kernel

theorem slice25_6_37 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 4607452394 = true := by
  decide +kernel

theorem slice25_6_21 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 3591494096 = true := by
  decide +kernel

theorem slice25_6_53 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 3369620958 = true := by
  decide +kernel

theorem slice25_6_13 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 3383617755 = true := by
  decide +kernel

theorem slice25_6_45 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 3208295260 = true := by
  decide +kernel

theorem slice25_6_29 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 5016448731 = true := by
  decide +kernel

theorem slice25_6_61 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 3112243183 = true := by
  decide +kernel

theorem slice25_6_3 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 31656241898 = true := by
  decide +kernel

theorem slice25_6_35 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 7643331104 = true := by
  decide +kernel

theorem slice25_6_19 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 5125276827 = true := by
  decide +kernel

theorem slice25_6_51 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 5009184463 = true := by
  decide +kernel

theorem slice25_6_11 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 4153704879 = true := by
  decide +kernel

theorem slice25_6_43 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 3646964002 = true := by
  decide +kernel

theorem slice25_6_27 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 4568112590 = true := by
  decide +kernel

theorem slice25_6_59 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 3331246350 = true := by
  decide +kernel

theorem slice25_6_7 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 0) 4370972970 = true := by
  decide +kernel

theorem slice25_6_39 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 0) 3262031897 = true := by
  decide +kernel

theorem slice25_6_23 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 0) 4465976886 = true := by
  decide +kernel

theorem slice25_6_55 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 0) 2922558012 = true := by
  decide +kernel

theorem slice25_6_15 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 0) 8404365541 = true := by
  decide +kernel

theorem slice25_6_47 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 0) 3299059652 = true := by
  decide +kernel

theorem slice25_6_31 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 0) 3288674622 = true := by
  decide +kernel

theorem slice25_6_63 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 0) 3585318896 = true := by
  decide +kernel

theorem overlap25_6 : sample 14 11 grid25.X 6 = 2344464 :=
  near_exact
    (partial_step (i := 5) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 4) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_step (i := 3) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 2) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_6_0)
                (leaf slice25_6_32))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_6_16)
                (leaf slice25_6_48)))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_6_8)
                (leaf slice25_6_40))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_6_24)
                (leaf slice25_6_56))))
          (partial_step (i := 2) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_6_4)
                (leaf slice25_6_36))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_6_20)
                (leaf slice25_6_52)))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_6_12)
                (leaf slice25_6_44))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_6_28)
                (leaf slice25_6_60)))))
        (partial_step (i := 3) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 2) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_6_2)
                (leaf slice25_6_34))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_6_18)
                (leaf slice25_6_50)))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_6_10)
                (leaf slice25_6_42))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_6_26)
                (leaf slice25_6_58))))
          (partial_step (i := 2) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_6_6)
                (leaf slice25_6_38))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_6_22)
                (leaf slice25_6_54)))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_6_14)
                (leaf slice25_6_46))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_6_30)
                (leaf slice25_6_62))))))
      (partial_step (i := 4) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_step (i := 3) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 2) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_6_1)
                (leaf slice25_6_33))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_6_17)
                (leaf slice25_6_49)))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_6_9)
                (leaf slice25_6_41))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_6_25)
                (leaf slice25_6_57))))
          (partial_step (i := 2) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_6_5)
                (leaf slice25_6_37))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_6_21)
                (leaf slice25_6_53)))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_6_13)
                (leaf slice25_6_45))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_6_29)
                (leaf slice25_6_61)))))
        (partial_step (i := 3) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 2) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_6_3)
                (leaf slice25_6_35))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_6_19)
                (leaf slice25_6_51)))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_6_11)
                (leaf slice25_6_43))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_6_27)
                (leaf slice25_6_59))))
          (partial_step (i := 2) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_6_7)
                (leaf slice25_6_39))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_6_23)
                (leaf slice25_6_55)))
            (partial_step (i := 1) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_6_15)
                (leaf slice25_6_47))
              (partial_step (i := 0) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_6_31)
                (leaf slice25_6_63)))))))
    (by decide) (by decide)

theorem slice25_7_0 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 2311992683218 = true := by
  decide +kernel

theorem slice25_7_32 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) (-5467260876) = true := by
  decide +kernel

theorem slice25_7_16 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 6579365545 = true := by
  decide +kernel

theorem slice25_7_48 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) 36670708237 = true := by
  decide +kernel

theorem slice25_7_8 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 11545521615 = true := by
  decide +kernel

theorem slice25_7_40 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 17718403458 = true := by
  decide +kernel

theorem slice25_7_24 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 42258730806 = true := by
  decide +kernel

theorem slice25_7_56 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) (-2052684192) = true := by
  decide +kernel

theorem slice25_7_4 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 7883875819 = true := by
  decide +kernel

theorem slice25_7_36 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 4881747137 = true := by
  decide +kernel

theorem slice25_7_20 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 18434038170 = true := by
  decide +kernel

theorem slice25_7_52 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) (-1717720188) = true := by
  decide +kernel

theorem slice25_7_12 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 36197902400 = true := by
  decide +kernel

theorem slice25_7_44 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 926769235 = true := by
  decide +kernel

theorem slice25_7_28 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 2251535502 = true := by
  decide +kernel

theorem slice25_7_60 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) 6858549678 = true := by
  decide +kernel

theorem slice25_7_2 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 4284570543 = true := by
  decide +kernel

theorem slice25_7_34 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 1669907105 = true := by
  decide +kernel

theorem slice25_7_18 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 5044882907 = true := by
  decide +kernel

theorem slice25_7_50 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) (-482737787) = true := by
  decide +kernel

theorem slice25_7_10 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 13944336789 = true := by
  decide +kernel

theorem slice25_7_42 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 419709831 = true := by
  decide +kernel

theorem slice25_7_26 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 425114113 = true := by
  decide +kernel

theorem slice25_7_58 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) 2550542069 = true := by
  decide +kernel

theorem slice25_7_6 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 29395469720 = true := by
  decide +kernel

theorem slice25_7_38 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 291741506 = true := by
  decide +kernel

theorem slice25_7_22 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 938754856 = true := by
  decide +kernel

theorem slice25_7_54 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) 1614062383 = true := by
  decide +kernel

theorem slice25_7_14 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 1926548492 = true := by
  decide +kernel

theorem slice25_7_46 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 2108416488 = true := by
  decide +kernel

theorem slice25_7_30 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 6677589181 = true := by
  decide +kernel

theorem slice25_7_62 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) (-278461306) = true := by
  decide +kernel

theorem slice25_7_1 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 1816652133 = true := by
  decide +kernel

theorem slice25_7_33 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 497383459 = true := by
  decide +kernel

theorem slice25_7_17 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 1483482280 = true := by
  decide +kernel

theorem slice25_7_49 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) (-137509795) = true := by
  decide +kernel

theorem slice25_7_9 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 3262585518 = true := by
  decide +kernel

theorem slice25_7_41 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 141747170 = true := by
  decide +kernel

theorem slice25_7_25 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 145797643 = true := by
  decide +kernel

theorem slice25_7_57 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) 719550494 = true := by
  decide +kernel

theorem slice25_7_5 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 10076011275 = true := by
  decide +kernel

theorem slice25_7_37 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 84557263 = true := by
  decide +kernel

theorem slice25_7_21 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 302380531 = true := by
  decide +kernel

theorem slice25_7_53 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) 438096318 = true := by
  decide +kernel

theorem slice25_7_13 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 453940163 = true := by
  decide +kernel

theorem slice25_7_45 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 656032352 = true := by
  decide +kernel

theorem slice25_7_29 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 2136889346 = true := by
  decide +kernel

theorem slice25_7_61 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) (-98736952) = true := by
  decide +kernel

theorem slice25_7_3 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 23010371257 = true := by
  decide +kernel

theorem slice25_7_35 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 115754781 = true := by
  decide +kernel

theorem slice25_7_19 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 326008132 = true := by
  decide +kernel

theorem slice25_7_51 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) 714513367 = true := by
  decide +kernel

theorem slice25_7_11 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 667362344 = true := by
  decide +kernel

theorem slice25_7_43 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 696112993 = true := by
  decide +kernel

theorem slice25_7_27 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 1604508063 = true := by
  decide +kernel

theorem slice25_7_59 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) (-54038919) = true := by
  decide +kernel

theorem slice25_7_7 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 1) 964871247 = true := by
  decide +kernel

theorem slice25_7_39 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 1) 503622635 = true := by
  decide +kernel

theorem slice25_7_23 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 1) 1768960365 = true := by
  decide +kernel

theorem slice25_7_55 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 1) (-135034068) = true := by
  decide +kernel

theorem slice25_7_15 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 1) 4695387343 = true := by
  decide +kernel

theorem slice25_7_47 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 1) 108148779 = true := by
  decide +kernel

theorem slice25_7_31 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 1) 241169305 = true := by
  decide +kernel

theorem slice25_7_63 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 1) 742009675 = true := by
  decide +kernel

theorem overlap25_7 : sample 14 11 grid25.X 7 = 2440076 :=
  near_exact
    (partial_step (i := 6) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 5) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_step (i := 4) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 3) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_7_0)
                (leaf slice25_7_32))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_7_16)
                (leaf slice25_7_48)))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_7_8)
                (leaf slice25_7_40))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_7_24)
                (leaf slice25_7_56))))
          (partial_step (i := 3) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_7_4)
                (leaf slice25_7_36))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_7_20)
                (leaf slice25_7_52)))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_7_12)
                (leaf slice25_7_44))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_7_28)
                (leaf slice25_7_60)))))
        (partial_step (i := 4) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 3) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_7_2)
                (leaf slice25_7_34))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_7_18)
                (leaf slice25_7_50)))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_7_10)
                (leaf slice25_7_42))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_7_26)
                (leaf slice25_7_58))))
          (partial_step (i := 3) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_7_6)
                (leaf slice25_7_38))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_7_22)
                (leaf slice25_7_54)))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_7_14)
                (leaf slice25_7_46))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_7_30)
                (leaf slice25_7_62))))))
      (partial_step (i := 5) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_step (i := 4) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 3) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_7_1)
                (leaf slice25_7_33))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_7_17)
                (leaf slice25_7_49)))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_7_9)
                (leaf slice25_7_41))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_7_25)
                (leaf slice25_7_57))))
          (partial_step (i := 3) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_7_5)
                (leaf slice25_7_37))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_7_21)
                (leaf slice25_7_53)))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_7_13)
                (leaf slice25_7_45))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_7_29)
                (leaf slice25_7_61)))))
        (partial_step (i := 4) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 3) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_7_3)
                (leaf slice25_7_35))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_7_19)
                (leaf slice25_7_51)))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_7_11)
                (leaf slice25_7_43))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_7_27)
                (leaf slice25_7_59))))
          (partial_step (i := 3) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_7_7)
                (leaf slice25_7_39))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_7_23)
                (leaf slice25_7_55)))
            (partial_step (i := 2) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_7_15)
                (leaf slice25_7_47))
              (partial_step (i := 1) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_7_31)
                (leaf slice25_7_63)))))))
    (by decide) (by decide)

theorem slice25_8_0 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 2328556347951 = true := by
  decide +kernel

theorem slice25_8_32 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) (-28689073584) = true := by
  decide +kernel

theorem slice25_8_16 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) (-4905649535) = true := by
  decide +kernel

theorem slice25_8_48 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) 46327238609 = true := by
  decide +kernel

theorem slice25_8_8 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 4675776685 = true := by
  decide +kernel

theorem slice25_8_40 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) 22259619485 = true := by
  decide +kernel

theorem slice25_8_24 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) 38049776285 = true := by
  decide +kernel

theorem slice25_8_56 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) (-4463010313) = true := by
  decide +kernel

theorem slice25_8_4 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 4098937186 = true := by
  decide +kernel

theorem slice25_8_36 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) 6698302312 = true := by
  decide +kernel

theorem slice25_8_20 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) 15875624551 = true := by
  decide +kernel

theorem slice25_8_52 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) (-2361566514) = true := by
  decide +kernel

theorem slice25_8_12 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 32985396196 = true := by
  decide +kernel

theorem slice25_8_44 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) (-519225782) = true := by
  decide +kernel

theorem slice25_8_28 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) 192693333 = true := by
  decide +kernel

theorem slice25_8_60 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) 8128124267 = true := by
  decide +kernel

theorem slice25_8_2 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 2476220255 = true := by
  decide +kernel

theorem slice25_8_34 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) 2300609594 = true := by
  decide +kernel

theorem slice25_8_18 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) 4242043555 = true := by
  decide +kernel

theorem slice25_8_50 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) (-716449328) = true := by
  decide +kernel

theorem slice25_8_10 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 12747209580 = true := by
  decide +kernel

theorem slice25_8_42 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) (-68884317) = true := by
  decide +kernel

theorem slice25_8_26 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) (-147732812) = true := by
  decide +kernel

theorem slice25_8_58 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) 2958017164 = true := by
  decide +kernel

theorem slice25_8_6 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 27473586743 = true := by
  decide +kernel

theorem slice25_8_38 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) (-357125956) = true := by
  decide +kernel

theorem slice25_8_22 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) 137325715 = true := by
  decide +kernel

theorem slice25_8_54 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) 2148323933 = true := by
  decide +kernel

theorem slice25_8_14 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 910038140 = true := by
  decide +kernel

theorem slice25_8_46 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) 2556532717 = true := by
  decide +kernel

theorem slice25_8_30 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) 5888035237 = true := by
  decide +kernel

theorem slice25_8_62 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) (-561373842) = true := by
  decide +kernel

theorem slice25_8_1 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 1103854996 = true := by
  decide +kernel

theorem slice25_8_33 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) 692827315 = true := by
  decide +kernel

theorem slice25_8_17 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) 1227307806 = true := by
  decide +kernel

theorem slice25_8_49 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) (-212197392) = true := by
  decide +kernel

theorem slice25_8_9 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 2947370702 = true := by
  decide +kernel

theorem slice25_8_41 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) 4653260 = true := by
  decide +kernel

theorem slice25_8_25 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) (-28663059) = true := by
  decide +kernel

theorem slice25_8_57 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) 841529308 = true := by
  decide +kernel

theorem slice25_8_5 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 9424486420 = true := by
  decide +kernel

theorem slice25_8_37 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) (-121608466) = true := by
  decide +kernel

theorem slice25_8_21 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) 57847690 = true := by
  decide +kernel

theorem slice25_8_53 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) 586812640 = true := by
  decide +kernel

theorem slice25_8_13 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 195630904 = true := by
  decide +kernel

theorem slice25_8_45 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) 785424701 = true := by
  decide +kernel

theorem slice25_8_29 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) 1893204508 = true := by
  decide +kernel

theorem slice25_8_61 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) (-178561922) = true := by
  decide +kernel

theorem slice25_8_3 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 22137320531 = true := by
  decide +kernel

theorem slice25_8_35 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) (-245594101) = true := by
  decide +kernel

theorem slice25_8_19 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) 3916330 = true := by
  decide +kernel

theorem slice25_8_51 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) 930304484 = true := by
  decide +kernel

theorem slice25_8_11 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 320466398 = true := by
  decide +kernel

theorem slice25_8_43 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) 862049849 = true := by
  decide +kernel

theorem slice25_8_27 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) 1412062034 = true := by
  decide +kernel

theorem slice25_8_59 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) (-153108248) = true := by
  decide +kernel

theorem slice25_8_7 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 2) 531789325 = true := by
  decide +kernel

theorem slice25_8_39 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 2) 675149853 = true := by
  decide +kernel

theorem slice25_8_23 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 2) 1514473116 = true := by
  decide +kernel

theorem slice25_8_55 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 2) (-200157442) = true := by
  decide +kernel

theorem slice25_8_15 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 2) 4298329789 = true := by
  decide +kernel

theorem slice25_8_47 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 2) (-44615613) = true := by
  decide +kernel

theorem slice25_8_31 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 2) 28001563 = true := by
  decide +kernel

theorem slice25_8_63 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 2) 861721003 = true := by
  decide +kernel

theorem overlap25_8 : sample 14 11 grid25.X 8 = 2517244 :=
  near_exact
    (partial_step (i := 7) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 6) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_step (i := 5) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 4) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_8_0)
                (leaf slice25_8_32))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_8_16)
                (leaf slice25_8_48)))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_8_8)
                (leaf slice25_8_40))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_8_24)
                (leaf slice25_8_56))))
          (partial_step (i := 4) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_8_4)
                (leaf slice25_8_36))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_8_20)
                (leaf slice25_8_52)))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_8_12)
                (leaf slice25_8_44))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_8_28)
                (leaf slice25_8_60)))))
        (partial_step (i := 5) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 4) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_8_2)
                (leaf slice25_8_34))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_8_18)
                (leaf slice25_8_50)))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_8_10)
                (leaf slice25_8_42))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_8_26)
                (leaf slice25_8_58))))
          (partial_step (i := 4) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_8_6)
                (leaf slice25_8_38))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_8_22)
                (leaf slice25_8_54)))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_8_14)
                (leaf slice25_8_46))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_8_30)
                (leaf slice25_8_62))))))
      (partial_step (i := 6) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_step (i := 5) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 4) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_8_1)
                (leaf slice25_8_33))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_8_17)
                (leaf slice25_8_49)))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_8_9)
                (leaf slice25_8_41))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_8_25)
                (leaf slice25_8_57))))
          (partial_step (i := 4) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_8_5)
                (leaf slice25_8_37))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_8_21)
                (leaf slice25_8_53)))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_8_13)
                (leaf slice25_8_45))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_8_29)
                (leaf slice25_8_61)))))
        (partial_step (i := 5) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 4) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_8_3)
                (leaf slice25_8_35))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_8_19)
                (leaf slice25_8_51)))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_8_11)
                (leaf slice25_8_43))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_8_27)
                (leaf slice25_8_59))))
          (partial_step (i := 4) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_8_7)
                (leaf slice25_8_39))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_8_23)
                (leaf slice25_8_55)))
            (partial_step (i := 3) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_8_15)
                (leaf slice25_8_47))
              (partial_step (i := 2) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_8_31)
                (leaf slice25_8_63)))))))
    (by decide) (by decide)

theorem slice25_9_0 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 2346309121129 = true := by
  decide +kernel

theorem slice25_9_32 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) (-50950113630) = true := by
  decide +kernel

theorem slice25_9_16 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) (-17391366809) = true := by
  decide +kernel

theorem slice25_9_48 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) 43979825447 = true := by
  decide +kernel

theorem slice25_9_8 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) (-1943802552) = true := by
  decide +kernel

theorem slice25_9_40 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) 19873209472 = true := by
  decide +kernel

theorem slice25_9_24 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) 35674157672 = true := by
  decide +kernel

theorem slice25_9_56 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) (-8252968532) = true := by
  decide +kernel

theorem slice25_9_4 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 862914272 = true := by
  decide +kernel

theorem slice25_9_36 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) 5917002216 = true := by
  decide +kernel

theorem slice25_9_20 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) 14820719803 = true := by
  decide +kernel

theorem slice25_9_52 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) (-3559073313) = true := by
  decide +kernel

theorem slice25_9_12 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) 31076447937 = true := by
  decide +kernel

theorem slice25_9_44 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) (-2171574820) = true := by
  decide +kernel

theorem slice25_9_28 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) (-1665520946) = true := by
  decide +kernel

theorem slice25_9_60 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) 7433779359 = true := by
  decide +kernel

theorem slice25_9_2 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 1012375365 = true := by
  decide +kernel

theorem slice25_9_34 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) 2006311254 = true := by
  decide +kernel

theorem slice25_9_18 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) 3930047486 = true := by
  decide +kernel

theorem slice25_9_50 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) (-1141522893) = true := by
  decide +kernel

theorem slice25_9_10 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) 11968916965 = true := by
  decide +kernel

theorem slice25_9_42 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) (-630106067) = true := by
  decide +kernel

theorem slice25_9_26 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) (-707806998) = true := by
  decide +kernel

theorem slice25_9_58 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) 2698638759 = true := by
  decide +kernel

theorem slice25_9_6 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 26427806857 = true := by
  decide +kernel

theorem slice25_9_38 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) (-1083759340) = true := by
  decide +kernel

theorem slice25_9_22 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) (-590941874) = true := by
  decide +kernel

theorem slice25_9_54 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) 1998450777 = true := by
  decide +kernel

theorem slice25_9_14 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) 2904307 = true := by
  decide +kernel

theorem slice25_9_46 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) 2263123183 = true := by
  decide +kernel

theorem slice25_9_30 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) 5481326365 = true := by
  decide +kernel

theorem slice25_9_62 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) (-1029160287) = true := by
  decide +kernel

theorem slice25_9_1 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 544174396 = true := by
  decide +kernel

theorem slice25_9_33 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) 599692604 = true := by
  decide +kernel

theorem slice25_9_17 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) 1130303967 = true := by
  decide +kernel

theorem slice25_9_49 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) (-343014386) = true := by
  decide +kernel

theorem slice25_9_9 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) 2731988771 = true := by
  decide +kernel

theorem slice25_9_41 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) (-157598622) = true := by
  decide +kernel

theorem slice25_9_25 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) (-196118329) = true := by
  decide +kernel

theorem slice25_9_57 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) 763990792 = true := by
  decide +kernel

theorem slice25_9_5 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 9070087982 = true := by
  decide +kernel

theorem slice25_9_37 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) (-350841498) = true := by
  decide +kernel

theorem slice25_9_21 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) (-162372850) = true := by
  decide +kernel

theorem slice25_9_53 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) 547963368 = true := by
  decide +kernel

theorem slice25_9_13 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) (-46837541) = true := by
  decide +kernel

theorem slice25_9_45 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) 695494660 = true := by
  decide +kernel

theorem slice25_9_29 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) 1762778130 = true := by
  decide +kernel

theorem slice25_9_61 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) (-317577609) = true := by
  decide +kernel

theorem slice25_9_3 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 21677077458 = true := by
  decide +kernel

theorem slice25_9_35 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) (-621845061) = true := by
  decide +kernel

theorem slice25_9_19 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) (-301262522) = true := by
  decide +kernel

theorem slice25_9_51 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) 872776004 = true := by
  decide +kernel

theorem slice25_9_11 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) 7933859 = true := by
  decide +kernel

theorem slice25_9_43 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) 760084715 = true := by
  decide +kernel

theorem slice25_9_27 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) 1307389632 = true := by
  decide +kernel

theorem slice25_9_59 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) (-311104729) = true := by
  decide +kernel

theorem slice25_9_7 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 3) 174293367 = true := by
  decide +kernel

theorem slice25_9_39 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 3) 591323721 = true := by
  decide +kernel

theorem slice25_9_23 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 3) 1403577175 = true := by
  decide +kernel

theorem slice25_9_55 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 3) (-321211304) = true := by
  decide +kernel

theorem slice25_9_15 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 3) 4059206024 = true := by
  decide +kernel

theorem slice25_9_47 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 3) (-220154305) = true := by
  decide +kernel

theorem slice25_9_31 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 3) (-164555370) = true := by
  decide +kernel

theorem slice25_9_63 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 3) 784674301 = true := by
  decide +kernel

theorem overlap25_9 : sample 14 11 grid25.X 9 = 2577443 :=
  near_exact
    (partial_step (i := 8) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 7) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_step (i := 6) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 5) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_9_0)
                (leaf slice25_9_32))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_9_16)
                (leaf slice25_9_48)))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_9_8)
                (leaf slice25_9_40))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_9_24)
                (leaf slice25_9_56))))
          (partial_step (i := 5) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_9_4)
                (leaf slice25_9_36))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_9_20)
                (leaf slice25_9_52)))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_9_12)
                (leaf slice25_9_44))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_9_28)
                (leaf slice25_9_60)))))
        (partial_step (i := 6) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 5) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_9_2)
                (leaf slice25_9_34))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_9_18)
                (leaf slice25_9_50)))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_9_10)
                (leaf slice25_9_42))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_9_26)
                (leaf slice25_9_58))))
          (partial_step (i := 5) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_9_6)
                (leaf slice25_9_38))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_9_22)
                (leaf slice25_9_54)))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_9_14)
                (leaf slice25_9_46))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_9_30)
                (leaf slice25_9_62))))))
      (partial_step (i := 7) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_step (i := 6) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 5) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_9_1)
                (leaf slice25_9_33))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_9_17)
                (leaf slice25_9_49)))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_9_9)
                (leaf slice25_9_41))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_9_25)
                (leaf slice25_9_57))))
          (partial_step (i := 5) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_9_5)
                (leaf slice25_9_37))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_9_21)
                (leaf slice25_9_53)))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_9_13)
                (leaf slice25_9_45))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_9_29)
                (leaf slice25_9_61)))))
        (partial_step (i := 6) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 5) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_9_3)
                (leaf slice25_9_35))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_9_19)
                (leaf slice25_9_51)))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_9_11)
                (leaf slice25_9_43))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_9_27)
                (leaf slice25_9_59))))
          (partial_step (i := 5) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_9_7)
                (leaf slice25_9_39))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_9_23)
                (leaf slice25_9_55)))
            (partial_step (i := 4) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_9_15)
                (leaf slice25_9_47))
              (partial_step (i := 3) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_9_31)
                (leaf slice25_9_63)))))))
    (by decide) (by decide)

theorem slice25_10_0 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) 2367609845828 = true := by
  decide +kernel

theorem slice25_10_32 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) (-61348337021) = true := by
  decide +kernel

theorem slice25_10_16 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) (-22014877905) = true := by
  decide +kernel

theorem slice25_10_48 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) 45191496726 = true := by
  decide +kernel

theorem slice25_10_8 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) (-4872557254) = true := by
  decide +kernel

theorem slice25_10_40 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) 19854562833 = true := by
  decide +kernel

theorem slice25_10_24 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) 35093354711 = true := by
  decide +kernel

theorem slice25_10_56 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) (-9558781066) = true := by
  decide +kernel

theorem slice25_10_4 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) (-713873393) = true := by
  decide +kernel

theorem slice25_10_36 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) 5999793518 = true := by
  decide +kernel

theorem slice25_10_20 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) 14422563509 = true := by
  decide +kernel

theorem slice25_10_52 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) (-3913549763) = true := by
  decide +kernel

theorem slice25_10_12 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) 30396799413 = true := by
  decide +kernel

theorem slice25_10_44 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) (-2876851776) = true := by
  decide +kernel

theorem slice25_10_28 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) (-2450668169) = true := by
  decide +kernel

theorem slice25_10_60 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) 7449613269 = true := by
  decide +kernel

theorem slice25_10_2 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) 243081893 = true := by
  decide +kernel

theorem slice25_10_34 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) 2033901364 = true := by
  decide +kernel

theorem slice25_10_18 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) 3817385744 = true := by
  decide +kernel

theorem slice25_10_50 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) (-1267452246) = true := by
  decide +kernel

theorem slice25_10_10 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) 11668344767 = true := by
  decide +kernel

theorem slice25_10_42 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) (-885551794) = true := by
  decide +kernel

theorem slice25_10_26 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) (-929978606) = true := by
  decide +kernel

theorem slice25_10_58 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) 2687519900 = true := by
  decide +kernel

theorem slice25_10_6 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) 26021710096 = true := by
  decide +kernel

theorem slice25_10_38 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) (-1412171421) = true := by
  decide +kernel

theorem slice25_10_22 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) (-894465776) = true := by
  decide +kernel

theorem slice25_10_54 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) 2055629615 = true := by
  decide +kernel

theorem slice25_10_14 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) (-416611955) = true := by
  decide +kernel

theorem slice25_10_46 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) 2255280697 = true := by
  decide +kernel

theorem slice25_10_30 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) 5341890712 = true := by
  decide +kernel

theorem slice25_10_62 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) (-1190281312) = true := by
  decide +kernel

theorem slice25_10_1 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) 235966777 = true := by
  decide +kernel

theorem slice25_10_33 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) 611391997 = true := by
  decide +kernel

theorem slice25_10_17 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) 1094424925 = true := by
  decide +kernel

theorem slice25_10_49 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) (-382007162) = true := by
  decide +kernel

theorem slice25_10_9 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) 2648663449 = true := by
  decide +kernel

theorem slice25_10_41 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) (-231501264) = true := by
  decide +kernel

theorem slice25_10_25 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) (-263446773) = true := by
  decide +kernel

theorem slice25_10_57 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) 760130165 = true := by
  decide +kernel

theorem slice25_10_5 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) 8924139036 = true := by
  decide +kernel

theorem slice25_10_37 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) (-455100691) = true := by
  decide +kernel

theorem slice25_10_21 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) (-255224068) = true := by
  decide +kernel

theorem slice25_10_53 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) 567854330 = true := by
  decide +kernel

theorem slice25_10_13 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) (-154488541) = true := by
  decide +kernel

theorem slice25_10_45 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) 690654619 = true := by
  decide +kernel

theorem slice25_10_29 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) 1717075029 = true := by
  decide +kernel

theorem slice25_10_61 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) (-364805893) = true := by
  decide +kernel

theorem slice25_10_3 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) 21527504707 = true := by
  decide +kernel

theorem slice25_10_35 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) (-799414692) = true := by
  decide +kernel

theorem slice25_10_19 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) (-424242398) = true := by
  decide +kernel

theorem slice25_10_51 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) 900651275 = true := by
  decide +kernel

theorem slice25_10_11 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) (-137028585) = true := by
  decide +kernel

theorem slice25_10_43 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) 757051775 = true := by
  decide +kernel

theorem slice25_10_27 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) 1276965134 = true := by
  decide +kernel

theorem slice25_10_59 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) (-365754548) = true := by
  decide +kernel

theorem slice25_10_7 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 4) (-6396881) = true := by
  decide +kernel

theorem slice25_10_39 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 4) 596418124 = true := by
  decide +kernel

theorem slice25_10_23 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 4) 1361728537 = true := by
  decide +kernel

theorem slice25_10_55 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 4) (-358992771) = true := by
  decide +kernel

theorem slice25_10_15 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 4) 3966795952 = true := by
  decide +kernel

theorem slice25_10_47 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 4) (-297417190) = true := by
  decide +kernel

theorem slice25_10_31 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 4) (-245944885) = true := by
  decide +kernel

theorem slice25_10_63 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 4) 783198628 = true := by
  decide +kernel

theorem overlap25_10 : sample 14 11 grid25.X 10 = 2621739 :=
  near_exact
    (partial_step (i := 9) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 8) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_step (i := 7) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 6) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_10_0)
                (leaf slice25_10_32))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_10_16)
                (leaf slice25_10_48)))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_10_8)
                (leaf slice25_10_40))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_10_24)
                (leaf slice25_10_56))))
          (partial_step (i := 6) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_10_4)
                (leaf slice25_10_36))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_10_20)
                (leaf slice25_10_52)))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_10_12)
                (leaf slice25_10_44))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_10_28)
                (leaf slice25_10_60)))))
        (partial_step (i := 7) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 6) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_10_2)
                (leaf slice25_10_34))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_10_18)
                (leaf slice25_10_50)))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_10_10)
                (leaf slice25_10_42))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_10_26)
                (leaf slice25_10_58))))
          (partial_step (i := 6) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_10_6)
                (leaf slice25_10_38))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_10_22)
                (leaf slice25_10_54)))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_10_14)
                (leaf slice25_10_46))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_10_30)
                (leaf slice25_10_62))))))
      (partial_step (i := 8) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_step (i := 7) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 6) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_10_1)
                (leaf slice25_10_33))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_10_17)
                (leaf slice25_10_49)))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_10_9)
                (leaf slice25_10_41))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_10_25)
                (leaf slice25_10_57))))
          (partial_step (i := 6) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_10_5)
                (leaf slice25_10_37))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_10_21)
                (leaf slice25_10_53)))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_10_13)
                (leaf slice25_10_45))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_10_29)
                (leaf slice25_10_61)))))
        (partial_step (i := 7) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 6) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_10_3)
                (leaf slice25_10_35))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_10_19)
                (leaf slice25_10_51)))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_10_11)
                (leaf slice25_10_43))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_10_27)
                (leaf slice25_10_59))))
          (partial_step (i := 6) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_10_7)
                (leaf slice25_10_39))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_10_23)
                (leaf slice25_10_55)))
            (partial_step (i := 5) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_10_15)
                (leaf slice25_10_47))
              (partial_step (i := 4) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_10_31)
                (leaf slice25_10_63)))))))
    (by decide) (by decide)

theorem slice25_11_0 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) 2382556304439 = true := by
  decide +kernel

theorem slice25_11_32 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) (-67210884972) = true := by
  decide +kernel

theorem slice25_11_16 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) (-25125353062) = true := by
  decide +kernel

theorem slice25_11_48 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) 45698980071 = true := by
  decide +kernel

theorem slice25_11_8 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) (-6829661224) = true := by
  decide +kernel

theorem slice25_11_40 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) 19664957699 = true := by
  decide +kernel

theorem slice25_11_24 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) 34866620983 = true := by
  decide +kernel

theorem slice25_11_56 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) (-10439069669) = true := by
  decide +kernel

theorem slice25_11_4 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) (-1780161907) = true := by
  decide +kernel

theorem slice25_11_36 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) 5974217036 = true := by
  decide +kernel

theorem slice25_11_20 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) 14253935789 = true := by
  decide +kernel

theorem slice25_11_52 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) (-4156656351) = true := by
  decide +kernel

theorem slice25_11_12 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) 30051505605 = true := by
  decide +kernel

theorem slice25_11_44 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) (-3312720629) = true := by
  decide +kernel

theorem slice25_11_28 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) (-2969595502) = true := by
  decide +kernel

theorem slice25_11_60 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) 7427276551 = true := by
  decide +kernel

theorem slice25_11_2 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) (-282792470) = true := by
  decide +kernel

theorem slice25_11_34 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) 2023636417 = true := by
  decide +kernel

theorem slice25_11_18 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) 3773049133 = true := by
  decide +kernel

theorem slice25_11_50 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) (-1354656249) = true := by
  decide +kernel

theorem slice25_11_10 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) 11504309381 = true := by
  decide +kernel

theorem slice25_11_42 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) (-1043697650) = true := by
  decide +kernel

theorem slice25_11_26 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) (-1077148483) = true := by
  decide +kernel

theorem slice25_11_58 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) 2670939523 = true := by
  decide +kernel

theorem slice25_11_6 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) 25811451425 = true := by
  decide +kernel

theorem slice25_11_38 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) (-1611096532) = true := by
  decide +kernel

theorem slice25_11_22 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) (-1095934355) = true := by
  decide +kernel

theorem slice25_11_54 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) 2076195638 = true := by
  decide +kernel

theorem slice25_11_14 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) (-698956039) = true := by
  decide +kernel

theorem slice25_11_46 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) 2233230534 = true := by
  decide +kernel

theorem slice25_11_30 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) 5276795912 = true := by
  decide +kernel

theorem slice25_11_62 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) (-1299679094) = true := by
  decide +kernel

theorem slice25_11_1 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) 23141314 = true := by
  decide +kernel

theorem slice25_11_33 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) 610366856 = true := by
  decide +kernel

theorem slice25_11_17 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) 1080356046 = true := by
  decide +kernel

theorem slice25_11_49 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) (-408999265) = true := by
  decide +kernel

theorem slice25_11_9 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) 2602546144 = true := by
  decide +kernel

theorem slice25_11_41 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) (-277785474) = true := by
  decide +kernel

theorem slice25_11_25 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) (-308073132) = true := by
  decide +kernel

theorem slice25_11_57 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) 754795854 = true := by
  decide +kernel

theorem slice25_11_5 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) 8845415380 = true := by
  decide +kernel

theorem slice25_11_37 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) (-518047817) = true := by
  decide +kernel

theorem slice25_11_21 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) (-316975122) = true := by
  decide +kernel

theorem slice25_11_53 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) 576349849 = true := by
  decide +kernel

theorem slice25_11_13 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) (-226794130) = true := by
  decide +kernel

theorem slice25_11_45 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) 682834864 = true := by
  decide +kernel

theorem slice25_11_29 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) 1694888160 = true := by
  decide +kernel

theorem slice25_11_61 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) (-397002530) = true := by
  decide +kernel

theorem slice25_11_3 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) 21454381204 = true := by
  decide +kernel

theorem slice25_11_35 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) (-904193691) = true := by
  decide +kernel

theorem slice25_11_19 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) (-506212451) = true := by
  decide +kernel

theorem slice25_11_51 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) 912546293 = true := by
  decide +kernel

theorem slice25_11_11 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) (-234513740) = true := by
  decide +kernel

theorem slice25_11_43 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) 748604642 = true := by
  decide +kernel

theorem slice25_11_27 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) 1263630360 = true := by
  decide +kernel

theorem slice25_11_59 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) (-402914851) = true := by
  decide +kernel

theorem slice25_11_7 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 5) (-129188743) = true := by
  decide +kernel

theorem slice25_11_39 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 5) 592470849 = true := by
  decide +kernel

theorem slice25_11_23 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 5) 1343187609 = true := by
  decide +kernel

theorem slice25_11_55 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 5) (-385032945) = true := by
  decide +kernel

theorem slice25_11_15 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 5) 3917276132 = true := by
  decide +kernel

theorem slice25_11_47 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 5) (-345255706) = true := by
  decide +kernel

theorem slice25_11_31 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 5) (-299936137) = true := by
  decide +kernel

theorem slice25_11_63 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 5) 779373770 = true := by
  decide +kernel

theorem overlap25_11 : sample 14 11 grid25.X 11 = 2650879 :=
  near_exact
    (partial_step (i := 10) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 9) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_step (i := 8) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 7) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_11_0)
                (leaf slice25_11_32))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_11_16)
                (leaf slice25_11_48)))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_11_8)
                (leaf slice25_11_40))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_11_24)
                (leaf slice25_11_56))))
          (partial_step (i := 7) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_11_4)
                (leaf slice25_11_36))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_11_20)
                (leaf slice25_11_52)))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_11_12)
                (leaf slice25_11_44))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_11_28)
                (leaf slice25_11_60)))))
        (partial_step (i := 8) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 7) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_11_2)
                (leaf slice25_11_34))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_11_18)
                (leaf slice25_11_50)))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_11_10)
                (leaf slice25_11_42))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_11_26)
                (leaf slice25_11_58))))
          (partial_step (i := 7) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_11_6)
                (leaf slice25_11_38))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_11_22)
                (leaf slice25_11_54)))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_11_14)
                (leaf slice25_11_46))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_11_30)
                (leaf slice25_11_62))))))
      (partial_step (i := 9) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_step (i := 8) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 7) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_11_1)
                (leaf slice25_11_33))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_11_17)
                (leaf slice25_11_49)))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_11_9)
                (leaf slice25_11_41))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_11_25)
                (leaf slice25_11_57))))
          (partial_step (i := 7) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_11_5)
                (leaf slice25_11_37))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_11_21)
                (leaf slice25_11_53)))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_11_13)
                (leaf slice25_11_45))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_11_29)
                (leaf slice25_11_61)))))
        (partial_step (i := 8) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 7) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_11_3)
                (leaf slice25_11_35))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_11_19)
                (leaf slice25_11_51)))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_11_11)
                (leaf slice25_11_43))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_11_27)
                (leaf slice25_11_59))))
          (partial_step (i := 7) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_11_7)
                (leaf slice25_11_39))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_11_23)
                (leaf slice25_11_55)))
            (partial_step (i := 6) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_11_15)
                (leaf slice25_11_47))
              (partial_step (i := 5) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_11_31)
                (leaf slice25_11_63)))))))
    (by decide) (by decide)

theorem slice25_12_0 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) 2387998835986 = true := by
  decide +kernel

theorem slice25_12_32 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) (-70702639796) = true := by
  decide +kernel

theorem slice25_12_16 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) (-26968341867) = true := by
  decide +kernel

theorem slice25_12_48 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) 46144847245 = true := by
  decide +kernel

theorem slice25_12_8 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) (-8047849984) = true := by
  decide +kernel

theorem slice25_12_40 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) 19624669879 = true := by
  decide +kernel

theorem slice25_12_24 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) 34741665884 = true := by
  decide +kernel

theorem slice25_12_56 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) (-10965602450) = true := by
  decide +kernel

theorem slice25_12_4 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) (-2469892713) = true := by
  decide +kernel

theorem slice25_12_36 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) 5990603128 = true := by
  decide +kernel

theorem slice25_12_20 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) 14148823883 = true := by
  decide +kernel

theorem slice25_12_52 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) (-4299613395) = true := by
  decide +kernel

theorem slice25_12_12 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) 29820500143 = true := by
  decide +kernel

theorem slice25_12_44 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) (-3574899085) = true := by
  decide +kernel

theorem slice25_12_28 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) (-3293561512) = true := by
  decide +kernel

theorem slice25_12_60 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) 7436917208 = true := by
  decide +kernel

theorem slice25_12_2 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) (-632946344) = true := by
  decide +kernel

theorem slice25_12_34 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) 2029936366 = true := by
  decide +kernel

theorem slice25_12_18 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) 3747218087 = true := by
  decide +kernel

theorem slice25_12_50 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) (-1406495024) = true := by
  decide +kernel

theorem slice25_12_10 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) 11392626161 = true := by
  decide +kernel

theorem slice25_12_42 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) (-1140483773) = true := by
  decide +kernel

theorem slice25_12_26 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) (-1168038913) = true := by
  decide +kernel

theorem slice25_12_58 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) 2668243944 = true := by
  decide +kernel

theorem slice25_12_6 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) 25645127725 = true := by
  decide +kernel

theorem slice25_12_38 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) (-1731961474) = true := by
  decide +kernel

theorem slice25_12_22 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) (-1221153804) = true := by
  decide +kernel

theorem slice25_12_54 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) 2097240105 = true := by
  decide +kernel

theorem slice25_12_14 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) (-879615975) = true := by
  decide +kernel

theorem slice25_12_46 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) 2229489619 = true := by
  decide +kernel

theorem slice25_12_30 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) 5236599957 = true := by
  decide +kernel

theorem slice25_12_62 : neat (total 14 5 ((((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) (-1366254186) = true := by
  decide +kernel

theorem slice25_12_1 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) (-121434674) = true := by
  decide +kernel

theorem slice25_12_33 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) 614175804 = true := by
  decide +kernel

theorem slice25_12_17 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) 1072366684 = true := by
  decide +kernel

theorem slice25_12_49 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) (-425164596) = true := by
  decide +kernel

theorem slice25_12_9 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) 2572352002 = true := by
  decide +kernel

theorem slice25_12_41 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) (-306290094) = true := by
  decide +kernel

theorem slice25_12_25 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) (-335880728) = true := by
  decide +kernel

theorem slice25_12_57 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) 753801450 = true := by
  decide +kernel

theorem slice25_12_5 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) 8782434667 = true := by
  decide +kernel

theorem slice25_12_37 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) (-556437118) = true := by
  decide +kernel

theorem slice25_12_21 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) (-355439135) = true := by
  decide +kernel

theorem slice25_12_53 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) 584188107 = true := by
  decide +kernel

theorem slice25_12_13 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) (-272426526) = true := by
  decide +kernel

theorem slice25_12_45 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) 680871731 = true := by
  decide +kernel

theorem slice25_12_29 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) 1680893958 = true := by
  decide +kernel

theorem slice25_12_61 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) (-416585609) = true := by
  decide +kernel

theorem slice25_12_3 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) 21372657121 = true := by
  decide +kernel

theorem slice25_12_35 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) (-967915584) = true := by
  decide +kernel

theorem slice25_12_19 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) (-556596585) = true := by
  decide +kernel

theorem slice25_12_51 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) 923450623 = true := by
  decide +kernel

theorem slice25_12_11 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) (-296770014) = true := by
  decide +kernel

theorem slice25_12_43 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) 746811233 = true := by
  decide +kernel

theorem slice25_12_27 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) 1256124714 = true := by
  decide +kernel

theorem slice25_12_59 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) (-425504348) = true := by
  decide +kernel

theorem slice25_12_7 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) 6) (-210088740) = true := by
  decide +kernel

theorem slice25_12_39 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) 6) 593421942 = true := by
  decide +kernel

theorem slice25_12_23 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) 6) 1331771805 = true := by
  decide +kernel

theorem slice25_12_55 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) 6) (-400699870) = true := by
  decide +kernel

theorem slice25_12_15 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) 6) 3882709284 = true := by
  decide +kernel

theorem slice25_12_47 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) 6) (-374444003) = true := by
  decide +kernel

theorem slice25_12_31 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) 6) (-333851275) = true := by
  decide +kernel

theorem slice25_12_63 : neat (total 14 5 ((((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) 6) 779454379 = true := by
  decide +kernel

theorem overlap25_12 : sample 14 11 grid25.X 12 = 2665334 :=
  near_exact
    (partial_step (i := 11) (k := 14) (c := 10) (A := grid25.X)
      (partial_step (i := 10) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inl))
        (partial_step (i := 9) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inl))
          (partial_step (i := 8) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_12_0)
                (leaf slice25_12_32))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_12_16)
                (leaf slice25_12_48)))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_12_8)
                (leaf slice25_12_40))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_12_24)
                (leaf slice25_12_56))))
          (partial_step (i := 8) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_12_4)
                (leaf slice25_12_36))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_12_20)
                (leaf slice25_12_52)))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_12_12)
                (leaf slice25_12_44))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_12_28)
                (leaf slice25_12_60)))))
        (partial_step (i := 9) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inl) ∘ Sum.inr))
          (partial_step (i := 8) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_12_2)
                (leaf slice25_12_34))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_12_18)
                (leaf slice25_12_50)))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_12_10)
                (leaf slice25_12_42))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_12_26)
                (leaf slice25_12_58))))
          (partial_step (i := 8) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_12_6)
                (leaf slice25_12_38))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_12_22)
                (leaf slice25_12_54)))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_12_14)
                (leaf slice25_12_46))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_12_30)
                (leaf slice25_12_62))))))
      (partial_step (i := 10) (k := 14) (c := 9) (A := (grid25.X ∘ Sum.inr))
        (partial_step (i := 9) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inl))
          (partial_step (i := 8) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_12_1)
                (leaf slice25_12_33))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_12_17)
                (leaf slice25_12_49)))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_12_9)
                (leaf slice25_12_41))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_12_25)
                (leaf slice25_12_57))))
          (partial_step (i := 8) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_12_5)
                (leaf slice25_12_37))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_12_21)
                (leaf slice25_12_53)))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_12_13)
                (leaf slice25_12_45))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_12_29)
                (leaf slice25_12_61)))))
        (partial_step (i := 9) (k := 14) (c := 8) (A := ((grid25.X ∘ Sum.inr) ∘ Sum.inr))
          (partial_step (i := 8) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_12_3)
                (leaf slice25_12_35))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_12_19)
                (leaf slice25_12_51)))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_12_11)
                (leaf slice25_12_43))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_12_27)
                (leaf slice25_12_59))))
          (partial_step (i := 8) (k := 14) (c := 7) (A := (((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl))
                (leaf slice25_12_7)
                (leaf slice25_12_39))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                (leaf slice25_12_23)
                (leaf slice25_12_55)))
            (partial_step (i := 7) (k := 14) (c := 6) (A := ((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl))
                (leaf slice25_12_15)
                (leaf slice25_12_47))
              (partial_step (i := 6) (k := 14) (c := 5) (A := (((((grid25.X ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr))
                (leaf slice25_12_31)
                (leaf slice25_12_63)))))))
    (by decide) (by decide)

end
end Theory.KitaevCut.RiseBits
