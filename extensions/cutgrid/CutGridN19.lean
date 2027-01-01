import CutBlocksData

/-!
# Exact intervals for the positive signed cut root
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.CutBits
noncomputable section

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  putInputs (source.parent.getD ".") 14 5
    21033277325441108131729582431 3557 594136256665484283396314226601 `Theory.KitaevCut.CutBits.grid19

theorem scalar19 : scalarTest 14 5 21033277325441108131729582431 3557 594136256665484283396314226601
    grid19.X grid19.Z = true := by decide +kernel

noncomputable def run19 : Cube 5 → Bool :=
  blockTest 14 5 21033277325441108131729582431 3557 594136256665484283396314226601
    grid19.X grid19.Y grid19.Z grid19.J

theorem part19_0 : run19 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_1 : run19 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_2 : run19 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_3 : run19 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_4 : run19 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_5 : run19 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_6 : run19 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_7 : run19 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_8 : run19 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_9 : run19 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_10 : run19 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_11 : run19 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_12 : run19 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_13 : run19 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_14 : run19 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_15 : run19 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = true := by
  decide +kernel

theorem part19_16 : run19 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_17 : run19 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_18 : run19 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_19 : run19 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_20 : run19 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_21 : run19 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_22 : run19 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_23 : run19 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_24 : run19 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_25 : run19 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_26 : run19 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_27 : run19 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_28 : run19 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_29 : run19 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_30 : run19 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = true := by
  decide +kernel

theorem part19_31 : run19 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = true := by
  decide +kernel

theorem blocks19 : ∀ i, run19 i = true :=
  (all_step (c := 4) _
    (all_step (c := 3) _
      (all_step (c := 2) _
        (all_step (c := 1) _
          (all_step (c := 0) _
            (all_last _ part19_0)
            (all_last _ part19_16))
          (all_step (c := 0) _
            (all_last _ part19_8)
            (all_last _ part19_24)))
        (all_step (c := 1) _
          (all_step (c := 0) _
            (all_last _ part19_4)
            (all_last _ part19_20))
          (all_step (c := 0) _
            (all_last _ part19_12)
            (all_last _ part19_28))))
      (all_step (c := 2) _
        (all_step (c := 1) _
          (all_step (c := 0) _
            (all_last _ part19_2)
            (all_last _ part19_18))
          (all_step (c := 0) _
            (all_last _ part19_10)
            (all_last _ part19_26)))
        (all_step (c := 1) _
          (all_step (c := 0) _
            (all_last _ part19_6)
            (all_last _ part19_22))
          (all_step (c := 0) _
            (all_last _ part19_14)
            (all_last _ part19_30)))))
    (all_step (c := 3) _
      (all_step (c := 2) _
        (all_step (c := 1) _
          (all_step (c := 0) _
            (all_last _ part19_1)
            (all_last _ part19_17))
          (all_step (c := 0) _
            (all_last _ part19_9)
            (all_last _ part19_25)))
        (all_step (c := 1) _
          (all_step (c := 0) _
            (all_last _ part19_5)
            (all_last _ part19_21))
          (all_step (c := 0) _
            (all_last _ part19_13)
            (all_last _ part19_29))))
      (all_step (c := 2) _
        (all_step (c := 1) _
          (all_step (c := 0) _
            (all_last _ part19_3)
            (all_last _ part19_19))
          (all_step (c := 0) _
            (all_last _ part19_11)
            (all_last _ part19_27)))
        (all_step (c := 1) _
          (all_step (c := 0) _
            (all_last _ part19_7)
            (all_last _ part19_23))
          (all_step (c := 0) _
            (all_last _ part19_15)
            (all_last _ part19_31))))))

theorem groupRoot19 : Enclosed 19 21033277325441108131729582431 3557 :=
  of_blocks (k := 14) (c := 5) (V := grid19.Y) (R := grid19.J) scalar19 blocks19

end
end Theory.KitaevCut.CutBits
