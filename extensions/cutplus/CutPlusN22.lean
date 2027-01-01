import CutBlocksData

/-!
# A simple positive root for the cut with 22 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.CutBits
noncomputable section

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  putInputs (source.parent.getD ".") 14 8
    20192694088917494655355494914 131072 100000000000000000000000000000 `Theory.KitaevCut.CutBits.grid22

theorem scalar22 : scalarTest 14 8 20192694088917494655355494914 131072 100000000000000000000000000000
    grid22.X grid22.Z = true := by decide +kernel

noncomputable def run22 : Cube 8 → Bool :=
  blockTest 14 8 20192694088917494655355494914 131072 100000000000000000000000000000
    grid22.X grid22.Y grid22.Z grid22.J

theorem part22_0 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_1 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_2 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_3 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_4 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_5 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_6 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_7 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_8 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_9 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_10 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_11 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_12 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_13 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_14 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_15 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_16 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_17 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_18 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_19 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_20 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_21 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_22 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_23 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_24 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_25 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_26 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_27 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_28 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_29 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_30 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_31 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_32 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_33 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_34 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_35 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_36 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_37 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_38 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_39 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_40 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_41 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_42 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_43 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_44 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_45 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_46 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_47 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_48 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_49 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_50 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_51 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_52 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_53 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_54 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_55 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_56 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_57 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_58 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_59 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_60 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_61 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_62 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_63 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_64 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_65 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_66 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_67 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_68 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_69 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_70 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_71 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_72 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_73 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_74 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_75 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_76 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_77 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_78 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_79 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_80 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_81 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_82 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_83 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_84 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_85 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_86 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_87 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_88 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_89 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_90 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_91 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_92 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_93 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_94 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_95 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_96 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_97 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_98 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_99 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_100 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_101 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_102 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_103 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_104 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_105 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_106 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_107 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_108 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_109 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_110 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_111 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_112 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_113 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_114 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_115 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_116 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_117 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_118 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_119 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_120 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_121 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_122 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_123 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_124 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_125 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_126 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_127 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) = true := by
  decide +kernel

theorem part22_128 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_129 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_130 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_131 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_132 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_133 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_134 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_135 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_136 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_137 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_138 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_139 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_140 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_141 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_142 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_143 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_144 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_145 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_146 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_147 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_148 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_149 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_150 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_151 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_152 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_153 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_154 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_155 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_156 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_157 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_158 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_159 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_160 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_161 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_162 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_163 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_164 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_165 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_166 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_167 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_168 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_169 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_170 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_171 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_172 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_173 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_174 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_175 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_176 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_177 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_178 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_179 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_180 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_181 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_182 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_183 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_184 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_185 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_186 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_187 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_188 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_189 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_190 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_191 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_192 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_193 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_194 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_195 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_196 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_197 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_198 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_199 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_200 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_201 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_202 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_203 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_204 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_205 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_206 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_207 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_208 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_209 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_210 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_211 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_212 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_213 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_214 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_215 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_216 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_217 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_218 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_219 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_220 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_221 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_222 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_223 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_224 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_225 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_226 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_227 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_228 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_229 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_230 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_231 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_232 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_233 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_234 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_235 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_236 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_237 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_238 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_239 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_240 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_241 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_242 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_243 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_244 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_245 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_246 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_247 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_248 : run22 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_249 : run22 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_250 : run22 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_251 : run22 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_252 : run22 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_253 : run22 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_254 : run22 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem part22_255 : run22 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) = true := by
  decide +kernel

theorem blocks22 : ∀ i, run22 i = true :=
  (all_step (c := 7) _
    (all_step (c := 6) _
      (all_step (c := 5) _
        (all_step (c := 4) _
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_0)
                  (all_last _ part22_128))
                (all_step (c := 0) _
                  (all_last _ part22_64)
                  (all_last _ part22_192)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_32)
                  (all_last _ part22_160))
                (all_step (c := 0) _
                  (all_last _ part22_96)
                  (all_last _ part22_224))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_16)
                  (all_last _ part22_144))
                (all_step (c := 0) _
                  (all_last _ part22_80)
                  (all_last _ part22_208)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_48)
                  (all_last _ part22_176))
                (all_step (c := 0) _
                  (all_last _ part22_112)
                  (all_last _ part22_240)))))
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_8)
                  (all_last _ part22_136))
                (all_step (c := 0) _
                  (all_last _ part22_72)
                  (all_last _ part22_200)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_40)
                  (all_last _ part22_168))
                (all_step (c := 0) _
                  (all_last _ part22_104)
                  (all_last _ part22_232))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_24)
                  (all_last _ part22_152))
                (all_step (c := 0) _
                  (all_last _ part22_88)
                  (all_last _ part22_216)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_56)
                  (all_last _ part22_184))
                (all_step (c := 0) _
                  (all_last _ part22_120)
                  (all_last _ part22_248))))))
        (all_step (c := 4) _
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_4)
                  (all_last _ part22_132))
                (all_step (c := 0) _
                  (all_last _ part22_68)
                  (all_last _ part22_196)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_36)
                  (all_last _ part22_164))
                (all_step (c := 0) _
                  (all_last _ part22_100)
                  (all_last _ part22_228))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_20)
                  (all_last _ part22_148))
                (all_step (c := 0) _
                  (all_last _ part22_84)
                  (all_last _ part22_212)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_52)
                  (all_last _ part22_180))
                (all_step (c := 0) _
                  (all_last _ part22_116)
                  (all_last _ part22_244)))))
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_12)
                  (all_last _ part22_140))
                (all_step (c := 0) _
                  (all_last _ part22_76)
                  (all_last _ part22_204)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_44)
                  (all_last _ part22_172))
                (all_step (c := 0) _
                  (all_last _ part22_108)
                  (all_last _ part22_236))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_28)
                  (all_last _ part22_156))
                (all_step (c := 0) _
                  (all_last _ part22_92)
                  (all_last _ part22_220)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_60)
                  (all_last _ part22_188))
                (all_step (c := 0) _
                  (all_last _ part22_124)
                  (all_last _ part22_252)))))))
      (all_step (c := 5) _
        (all_step (c := 4) _
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_2)
                  (all_last _ part22_130))
                (all_step (c := 0) _
                  (all_last _ part22_66)
                  (all_last _ part22_194)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_34)
                  (all_last _ part22_162))
                (all_step (c := 0) _
                  (all_last _ part22_98)
                  (all_last _ part22_226))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_18)
                  (all_last _ part22_146))
                (all_step (c := 0) _
                  (all_last _ part22_82)
                  (all_last _ part22_210)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_50)
                  (all_last _ part22_178))
                (all_step (c := 0) _
                  (all_last _ part22_114)
                  (all_last _ part22_242)))))
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_10)
                  (all_last _ part22_138))
                (all_step (c := 0) _
                  (all_last _ part22_74)
                  (all_last _ part22_202)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_42)
                  (all_last _ part22_170))
                (all_step (c := 0) _
                  (all_last _ part22_106)
                  (all_last _ part22_234))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_26)
                  (all_last _ part22_154))
                (all_step (c := 0) _
                  (all_last _ part22_90)
                  (all_last _ part22_218)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_58)
                  (all_last _ part22_186))
                (all_step (c := 0) _
                  (all_last _ part22_122)
                  (all_last _ part22_250))))))
        (all_step (c := 4) _
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_6)
                  (all_last _ part22_134))
                (all_step (c := 0) _
                  (all_last _ part22_70)
                  (all_last _ part22_198)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_38)
                  (all_last _ part22_166))
                (all_step (c := 0) _
                  (all_last _ part22_102)
                  (all_last _ part22_230))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_22)
                  (all_last _ part22_150))
                (all_step (c := 0) _
                  (all_last _ part22_86)
                  (all_last _ part22_214)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_54)
                  (all_last _ part22_182))
                (all_step (c := 0) _
                  (all_last _ part22_118)
                  (all_last _ part22_246)))))
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_14)
                  (all_last _ part22_142))
                (all_step (c := 0) _
                  (all_last _ part22_78)
                  (all_last _ part22_206)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_46)
                  (all_last _ part22_174))
                (all_step (c := 0) _
                  (all_last _ part22_110)
                  (all_last _ part22_238))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_30)
                  (all_last _ part22_158))
                (all_step (c := 0) _
                  (all_last _ part22_94)
                  (all_last _ part22_222)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_62)
                  (all_last _ part22_190))
                (all_step (c := 0) _
                  (all_last _ part22_126)
                  (all_last _ part22_254))))))))
    (all_step (c := 6) _
      (all_step (c := 5) _
        (all_step (c := 4) _
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_1)
                  (all_last _ part22_129))
                (all_step (c := 0) _
                  (all_last _ part22_65)
                  (all_last _ part22_193)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_33)
                  (all_last _ part22_161))
                (all_step (c := 0) _
                  (all_last _ part22_97)
                  (all_last _ part22_225))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_17)
                  (all_last _ part22_145))
                (all_step (c := 0) _
                  (all_last _ part22_81)
                  (all_last _ part22_209)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_49)
                  (all_last _ part22_177))
                (all_step (c := 0) _
                  (all_last _ part22_113)
                  (all_last _ part22_241)))))
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_9)
                  (all_last _ part22_137))
                (all_step (c := 0) _
                  (all_last _ part22_73)
                  (all_last _ part22_201)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_41)
                  (all_last _ part22_169))
                (all_step (c := 0) _
                  (all_last _ part22_105)
                  (all_last _ part22_233))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_25)
                  (all_last _ part22_153))
                (all_step (c := 0) _
                  (all_last _ part22_89)
                  (all_last _ part22_217)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_57)
                  (all_last _ part22_185))
                (all_step (c := 0) _
                  (all_last _ part22_121)
                  (all_last _ part22_249))))))
        (all_step (c := 4) _
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_5)
                  (all_last _ part22_133))
                (all_step (c := 0) _
                  (all_last _ part22_69)
                  (all_last _ part22_197)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_37)
                  (all_last _ part22_165))
                (all_step (c := 0) _
                  (all_last _ part22_101)
                  (all_last _ part22_229))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_21)
                  (all_last _ part22_149))
                (all_step (c := 0) _
                  (all_last _ part22_85)
                  (all_last _ part22_213)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_53)
                  (all_last _ part22_181))
                (all_step (c := 0) _
                  (all_last _ part22_117)
                  (all_last _ part22_245)))))
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_13)
                  (all_last _ part22_141))
                (all_step (c := 0) _
                  (all_last _ part22_77)
                  (all_last _ part22_205)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_45)
                  (all_last _ part22_173))
                (all_step (c := 0) _
                  (all_last _ part22_109)
                  (all_last _ part22_237))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_29)
                  (all_last _ part22_157))
                (all_step (c := 0) _
                  (all_last _ part22_93)
                  (all_last _ part22_221)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_61)
                  (all_last _ part22_189))
                (all_step (c := 0) _
                  (all_last _ part22_125)
                  (all_last _ part22_253)))))))
      (all_step (c := 5) _
        (all_step (c := 4) _
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_3)
                  (all_last _ part22_131))
                (all_step (c := 0) _
                  (all_last _ part22_67)
                  (all_last _ part22_195)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_35)
                  (all_last _ part22_163))
                (all_step (c := 0) _
                  (all_last _ part22_99)
                  (all_last _ part22_227))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_19)
                  (all_last _ part22_147))
                (all_step (c := 0) _
                  (all_last _ part22_83)
                  (all_last _ part22_211)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_51)
                  (all_last _ part22_179))
                (all_step (c := 0) _
                  (all_last _ part22_115)
                  (all_last _ part22_243)))))
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_11)
                  (all_last _ part22_139))
                (all_step (c := 0) _
                  (all_last _ part22_75)
                  (all_last _ part22_203)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_43)
                  (all_last _ part22_171))
                (all_step (c := 0) _
                  (all_last _ part22_107)
                  (all_last _ part22_235))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_27)
                  (all_last _ part22_155))
                (all_step (c := 0) _
                  (all_last _ part22_91)
                  (all_last _ part22_219)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_59)
                  (all_last _ part22_187))
                (all_step (c := 0) _
                  (all_last _ part22_123)
                  (all_last _ part22_251))))))
        (all_step (c := 4) _
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_7)
                  (all_last _ part22_135))
                (all_step (c := 0) _
                  (all_last _ part22_71)
                  (all_last _ part22_199)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_39)
                  (all_last _ part22_167))
                (all_step (c := 0) _
                  (all_last _ part22_103)
                  (all_last _ part22_231))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_23)
                  (all_last _ part22_151))
                (all_step (c := 0) _
                  (all_last _ part22_87)
                  (all_last _ part22_215)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_55)
                  (all_last _ part22_183))
                (all_step (c := 0) _
                  (all_last _ part22_119)
                  (all_last _ part22_247)))))
          (all_step (c := 3) _
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_15)
                  (all_last _ part22_143))
                (all_step (c := 0) _
                  (all_last _ part22_79)
                  (all_last _ part22_207)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_47)
                  (all_last _ part22_175))
                (all_step (c := 0) _
                  (all_last _ part22_111)
                  (all_last _ part22_239))))
            (all_step (c := 2) _
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_31)
                  (all_last _ part22_159))
                (all_step (c := 0) _
                  (all_last _ part22_95)
                  (all_last _ part22_223)))
              (all_step (c := 1) _
                (all_step (c := 0) _
                  (all_last _ part22_63)
                  (all_last _ part22_191))
                (all_step (c := 0) _
                  (all_last _ part22_127)
                  (all_last _ part22_255)))))))))

theorem groupRoot22 : Enclosed 22 20192694088917494655355494914 131072 :=
  of_blocks (k := 14) (c := 8) (V := grid22.Y) (R := grid22.J) scalar22 blocks22

end
end Theory.KitaevCut.CutBits
