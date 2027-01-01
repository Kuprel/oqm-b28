import CutBlocksData

/-!
# A simple positive root for the cut with 21 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.CutBits
noncomputable section

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  putInputs (source.parent.getD ".") 14 7
    20450776245806005219334602489 131072 100000000000000000000000000000 `Theory.KitaevCut.CutBits.grid21

theorem scalar21 : scalarTest 14 7 20450776245806005219334602489 131072 100000000000000000000000000000
    grid21.X grid21.Z = true := by decide +kernel

noncomputable def run21 : Cube 7 → Bool :=
  blockTest 14 7 20450776245806005219334602489 131072 100000000000000000000000000000
    grid21.X grid21.Y grid21.Z grid21.J

theorem part21_0 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_1 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_2 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_3 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_4 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_5 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_6 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_7 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_8 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_9 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_10 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_11 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_12 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_13 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_14 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_15 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_16 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_17 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_18 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_19 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_20 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_21 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_22 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_23 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_24 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_25 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_26 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_27 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_28 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_29 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_30 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_31 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_32 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_33 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_34 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_35 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_36 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_37 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_38 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_39 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_40 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_41 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_42 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_43 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_44 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_45 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_46 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_47 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_48 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_49 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_50 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_51 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_52 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_53 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_54 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_55 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_56 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_57 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_58 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_59 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_60 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_61 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_62 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_63 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) = true := by
  decide +kernel

theorem part21_64 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_65 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_66 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_67 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_68 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_69 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_70 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_71 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_72 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_73 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_74 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_75 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_76 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_77 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_78 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_79 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_80 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_81 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_82 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_83 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_84 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_85 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_86 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_87 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_88 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_89 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_90 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_91 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_92 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_93 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_94 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_95 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_96 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_97 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_98 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_99 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_100 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_101 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_102 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_103 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_104 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_105 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_106 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_107 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_108 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_109 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_110 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_111 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_112 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_113 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_114 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_115 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_116 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_117 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_118 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_119 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_120 : run21 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_121 : run21 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_122 : run21 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_123 : run21 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_124 : run21 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_125 : run21 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_126 : run21 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem part21_127 : run21 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) = true := by
  decide +kernel

theorem blocks21 : ∀ i, run21 i = true :=
  (all_step (c := 6) _
    (all_step (c := 5) _
      (all_step (c := 4) _
        (all_step (c := 3) _
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_0)
                (all_last _ part21_64))
              (all_step (c := 0) _
                (all_last _ part21_32)
                (all_last _ part21_96)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_16)
                (all_last _ part21_80))
              (all_step (c := 0) _
                (all_last _ part21_48)
                (all_last _ part21_112))))
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_8)
                (all_last _ part21_72))
              (all_step (c := 0) _
                (all_last _ part21_40)
                (all_last _ part21_104)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_24)
                (all_last _ part21_88))
              (all_step (c := 0) _
                (all_last _ part21_56)
                (all_last _ part21_120)))))
        (all_step (c := 3) _
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_4)
                (all_last _ part21_68))
              (all_step (c := 0) _
                (all_last _ part21_36)
                (all_last _ part21_100)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_20)
                (all_last _ part21_84))
              (all_step (c := 0) _
                (all_last _ part21_52)
                (all_last _ part21_116))))
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_12)
                (all_last _ part21_76))
              (all_step (c := 0) _
                (all_last _ part21_44)
                (all_last _ part21_108)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_28)
                (all_last _ part21_92))
              (all_step (c := 0) _
                (all_last _ part21_60)
                (all_last _ part21_124))))))
      (all_step (c := 4) _
        (all_step (c := 3) _
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_2)
                (all_last _ part21_66))
              (all_step (c := 0) _
                (all_last _ part21_34)
                (all_last _ part21_98)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_18)
                (all_last _ part21_82))
              (all_step (c := 0) _
                (all_last _ part21_50)
                (all_last _ part21_114))))
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_10)
                (all_last _ part21_74))
              (all_step (c := 0) _
                (all_last _ part21_42)
                (all_last _ part21_106)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_26)
                (all_last _ part21_90))
              (all_step (c := 0) _
                (all_last _ part21_58)
                (all_last _ part21_122)))))
        (all_step (c := 3) _
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_6)
                (all_last _ part21_70))
              (all_step (c := 0) _
                (all_last _ part21_38)
                (all_last _ part21_102)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_22)
                (all_last _ part21_86))
              (all_step (c := 0) _
                (all_last _ part21_54)
                (all_last _ part21_118))))
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_14)
                (all_last _ part21_78))
              (all_step (c := 0) _
                (all_last _ part21_46)
                (all_last _ part21_110)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_30)
                (all_last _ part21_94))
              (all_step (c := 0) _
                (all_last _ part21_62)
                (all_last _ part21_126)))))))
    (all_step (c := 5) _
      (all_step (c := 4) _
        (all_step (c := 3) _
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_1)
                (all_last _ part21_65))
              (all_step (c := 0) _
                (all_last _ part21_33)
                (all_last _ part21_97)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_17)
                (all_last _ part21_81))
              (all_step (c := 0) _
                (all_last _ part21_49)
                (all_last _ part21_113))))
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_9)
                (all_last _ part21_73))
              (all_step (c := 0) _
                (all_last _ part21_41)
                (all_last _ part21_105)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_25)
                (all_last _ part21_89))
              (all_step (c := 0) _
                (all_last _ part21_57)
                (all_last _ part21_121)))))
        (all_step (c := 3) _
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_5)
                (all_last _ part21_69))
              (all_step (c := 0) _
                (all_last _ part21_37)
                (all_last _ part21_101)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_21)
                (all_last _ part21_85))
              (all_step (c := 0) _
                (all_last _ part21_53)
                (all_last _ part21_117))))
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_13)
                (all_last _ part21_77))
              (all_step (c := 0) _
                (all_last _ part21_45)
                (all_last _ part21_109)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_29)
                (all_last _ part21_93))
              (all_step (c := 0) _
                (all_last _ part21_61)
                (all_last _ part21_125))))))
      (all_step (c := 4) _
        (all_step (c := 3) _
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_3)
                (all_last _ part21_67))
              (all_step (c := 0) _
                (all_last _ part21_35)
                (all_last _ part21_99)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_19)
                (all_last _ part21_83))
              (all_step (c := 0) _
                (all_last _ part21_51)
                (all_last _ part21_115))))
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_11)
                (all_last _ part21_75))
              (all_step (c := 0) _
                (all_last _ part21_43)
                (all_last _ part21_107)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_27)
                (all_last _ part21_91))
              (all_step (c := 0) _
                (all_last _ part21_59)
                (all_last _ part21_123)))))
        (all_step (c := 3) _
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_7)
                (all_last _ part21_71))
              (all_step (c := 0) _
                (all_last _ part21_39)
                (all_last _ part21_103)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_23)
                (all_last _ part21_87))
              (all_step (c := 0) _
                (all_last _ part21_55)
                (all_last _ part21_119))))
          (all_step (c := 2) _
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_15)
                (all_last _ part21_79))
              (all_step (c := 0) _
                (all_last _ part21_47)
                (all_last _ part21_111)))
            (all_step (c := 1) _
              (all_step (c := 0) _
                (all_last _ part21_31)
                (all_last _ part21_95))
              (all_step (c := 0) _
                (all_last _ part21_63)
                (all_last _ part21_127))))))))

theorem groupRoot21 : Enclosed 21 20450776245806005219334602489 131072 :=
  of_blocks (k := 14) (c := 7) (V := grid21.Y) (R := grid21.J) scalar21 blocks21

end
end Theory.KitaevCut.CutBits
