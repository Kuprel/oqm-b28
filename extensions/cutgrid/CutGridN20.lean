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
  putInputs (source.parent.getD ".") 14 6
    20730023004161624906016964917 2902 402454360640287172803669523066 `Theory.KitaevCut.CutBits.grid20

theorem scalar20 : scalarTest 14 6 20730023004161624906016964917 2902 402454360640287172803669523066
    grid20.X grid20.Z = true := by decide +kernel

noncomputable def run20 : Cube 6 → Bool :=
  blockTest 14 6 20730023004161624906016964917 2902 402454360640287172803669523066
    grid20.X grid20.Y grid20.Z grid20.J

theorem part20_0 : run20 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_1 : run20 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_2 : run20 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_3 : run20 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_4 : run20 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_5 : run20 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_6 : run20 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_7 : run20 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_8 : run20 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_9 : run20 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_10 : run20 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_11 : run20 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_12 : run20 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_13 : run20 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_14 : run20 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_15 : run20 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_16 : run20 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_17 : run20 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_18 : run20 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_19 : run20 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_20 : run20 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_21 : run20 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_22 : run20 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_23 : run20 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_24 : run20 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_25 : run20 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_26 : run20 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_27 : run20 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_28 : run20 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_29 : run20 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_30 : run20 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_31 : run20 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) = true := by
  decide +kernel

theorem part20_32 : run20 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_33 : run20 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_34 : run20 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_35 : run20 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_36 : run20 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_37 : run20 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_38 : run20 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_39 : run20 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_40 : run20 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_41 : run20 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_42 : run20 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_43 : run20 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_44 : run20 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_45 : run20 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_46 : run20 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_47 : run20 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_48 : run20 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_49 : run20 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_50 : run20 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_51 : run20 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_52 : run20 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_53 : run20 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_54 : run20 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_55 : run20 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_56 : run20 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_57 : run20 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_58 : run20 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_59 : run20 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_60 : run20 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_61 : run20 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_62 : run20 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem part20_63 : run20 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) = true := by
  decide +kernel

theorem blocks20 : ∀ i, run20 i = true :=
  (all_step (c := 5) _
    (all_step (c := 4) _
      (all_step (c := 3) _
        (all_step (c := 2) _
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_0)
              (all_last _ part20_32))
            (all_step (c := 0) _
              (all_last _ part20_16)
              (all_last _ part20_48)))
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_8)
              (all_last _ part20_40))
            (all_step (c := 0) _
              (all_last _ part20_24)
              (all_last _ part20_56))))
        (all_step (c := 2) _
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_4)
              (all_last _ part20_36))
            (all_step (c := 0) _
              (all_last _ part20_20)
              (all_last _ part20_52)))
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_12)
              (all_last _ part20_44))
            (all_step (c := 0) _
              (all_last _ part20_28)
              (all_last _ part20_60)))))
      (all_step (c := 3) _
        (all_step (c := 2) _
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_2)
              (all_last _ part20_34))
            (all_step (c := 0) _
              (all_last _ part20_18)
              (all_last _ part20_50)))
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_10)
              (all_last _ part20_42))
            (all_step (c := 0) _
              (all_last _ part20_26)
              (all_last _ part20_58))))
        (all_step (c := 2) _
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_6)
              (all_last _ part20_38))
            (all_step (c := 0) _
              (all_last _ part20_22)
              (all_last _ part20_54)))
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_14)
              (all_last _ part20_46))
            (all_step (c := 0) _
              (all_last _ part20_30)
              (all_last _ part20_62))))))
    (all_step (c := 4) _
      (all_step (c := 3) _
        (all_step (c := 2) _
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_1)
              (all_last _ part20_33))
            (all_step (c := 0) _
              (all_last _ part20_17)
              (all_last _ part20_49)))
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_9)
              (all_last _ part20_41))
            (all_step (c := 0) _
              (all_last _ part20_25)
              (all_last _ part20_57))))
        (all_step (c := 2) _
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_5)
              (all_last _ part20_37))
            (all_step (c := 0) _
              (all_last _ part20_21)
              (all_last _ part20_53)))
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_13)
              (all_last _ part20_45))
            (all_step (c := 0) _
              (all_last _ part20_29)
              (all_last _ part20_61)))))
      (all_step (c := 3) _
        (all_step (c := 2) _
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_3)
              (all_last _ part20_35))
            (all_step (c := 0) _
              (all_last _ part20_19)
              (all_last _ part20_51)))
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_11)
              (all_last _ part20_43))
            (all_step (c := 0) _
              (all_last _ part20_27)
              (all_last _ part20_59))))
        (all_step (c := 2) _
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_7)
              (all_last _ part20_39))
            (all_step (c := 0) _
              (all_last _ part20_23)
              (all_last _ part20_55)))
          (all_step (c := 1) _
            (all_step (c := 0) _
              (all_last _ part20_15)
              (all_last _ part20_47))
            (all_step (c := 0) _
              (all_last _ part20_31)
              (all_last _ part20_63)))))))

theorem groupRoot20 : Enclosed 20 20730023004161624906016964917 2902 :=
  of_blocks (k := 14) (c := 6) (V := grid20.Y) (R := grid20.J) scalar20 blocks20

end
end Theory.KitaevCut.CutBits
