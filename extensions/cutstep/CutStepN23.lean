import CutBlocksData

/-!
# A simple positive root for the cut with 23 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.CutBits
noncomputable section

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  putInputs (source.parent.getD ".") 14 9
    19953373174076499632263372645 131072 100000000000000000000000000000 `Theory.KitaevCut.CutBits.grid23

theorem scalar23 : scalarTest 14 9 19953373174076499632263372645 131072 100000000000000000000000000000
    grid23.X grid23.Z = true := by decide +kernel

noncomputable def run23 : Cube 9 → Bool :=
  blockTest 14 9 19953373174076499632263372645 131072 100000000000000000000000000000
    grid23.X grid23.Y grid23.Z grid23.J

theorem part23_0 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_1 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_2 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_3 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_4 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_5 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_6 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_7 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_8 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_9 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_10 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_11 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_12 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_13 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_14 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_15 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_16 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_17 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_18 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_19 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_20 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_21 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_22 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_23 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_24 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_25 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_26 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_27 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_28 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_29 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_30 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_31 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_32 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_33 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_34 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_35 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_36 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_37 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_38 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_39 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_40 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_41 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_42 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_43 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_44 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_45 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_46 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_47 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_48 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_49 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_50 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_51 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_52 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_53 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_54 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_55 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_56 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_57 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_58 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_59 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_60 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_61 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_62 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_63 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_64 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_65 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_66 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_67 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_68 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_69 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_70 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_71 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_72 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_73 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_74 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_75 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_76 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_77 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_78 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_79 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_80 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_81 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_82 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_83 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_84 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_85 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_86 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_87 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_88 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_89 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_90 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_91 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_92 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_93 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_94 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_95 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_96 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_97 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_98 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_99 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_100 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_101 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_102 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_103 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_104 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_105 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_106 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_107 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_108 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_109 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_110 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_111 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_112 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_113 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_114 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_115 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_116 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_117 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_118 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_119 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_120 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_121 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_122 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_123 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_124 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_125 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_126 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_127 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_128 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_129 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_130 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_131 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_132 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_133 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_134 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_135 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_136 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_137 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_138 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_139 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_140 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_141 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_142 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_143 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_144 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_145 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_146 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_147 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_148 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_149 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_150 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_151 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_152 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_153 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_154 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_155 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_156 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_157 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_158 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_159 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_160 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_161 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_162 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_163 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_164 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_165 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_166 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_167 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_168 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_169 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_170 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_171 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_172 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_173 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_174 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_175 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_176 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_177 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_178 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_179 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_180 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_181 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_182 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_183 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_184 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_185 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_186 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_187 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_188 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_189 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_190 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_191 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_192 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_193 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_194 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_195 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_196 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_197 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_198 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_199 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_200 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_201 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_202 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_203 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_204 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_205 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_206 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_207 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_208 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_209 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_210 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_211 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_212 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_213 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_214 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_215 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_216 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_217 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_218 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_219 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_220 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_221 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_222 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_223 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_224 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_225 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_226 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_227 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_228 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_229 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_230 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_231 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_232 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_233 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_234 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_235 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_236 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_237 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_238 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_239 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_240 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_241 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_242 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_243 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_244 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_245 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_246 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_247 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_248 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_249 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_250 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_251 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_252 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_253 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_254 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_255 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) = true := by
  decide +kernel

theorem part23_256 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_257 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_258 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_259 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_260 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_261 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_262 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_263 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_264 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_265 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_266 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_267 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_268 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_269 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_270 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_271 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_272 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_273 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_274 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_275 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_276 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_277 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_278 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_279 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_280 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_281 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_282 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_283 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_284 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_285 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_286 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_287 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_288 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_289 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_290 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_291 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_292 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_293 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_294 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_295 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_296 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_297 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_298 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_299 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_300 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_301 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_302 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_303 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_304 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_305 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_306 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_307 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_308 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_309 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_310 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_311 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_312 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_313 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_314 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_315 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_316 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_317 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_318 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_319 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_320 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_321 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_322 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_323 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_324 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_325 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_326 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_327 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_328 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_329 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_330 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_331 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_332 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_333 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_334 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_335 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_336 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_337 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_338 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_339 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_340 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_341 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_342 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_343 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_344 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_345 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_346 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_347 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_348 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_349 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_350 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_351 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_352 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_353 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_354 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_355 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_356 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_357 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_358 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_359 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_360 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_361 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_362 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_363 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_364 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_365 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_366 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_367 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_368 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_369 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_370 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_371 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_372 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_373 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_374 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_375 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_376 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_377 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_378 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_379 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_380 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_381 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_382 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_383 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_384 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_385 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_386 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_387 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_388 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_389 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_390 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_391 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_392 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_393 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_394 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_395 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_396 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_397 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_398 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_399 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_400 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_401 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_402 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_403 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_404 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_405 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_406 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_407 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_408 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_409 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_410 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_411 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_412 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_413 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_414 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_415 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_416 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_417 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_418 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_419 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_420 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_421 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_422 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_423 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_424 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_425 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_426 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_427 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_428 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_429 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_430 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_431 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_432 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_433 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_434 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_435 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_436 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_437 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_438 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_439 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_440 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_441 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_442 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_443 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_444 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_445 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_446 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_447 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_448 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_449 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_450 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_451 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_452 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_453 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_454 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_455 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_456 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_457 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_458 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_459 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_460 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_461 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_462 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_463 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_464 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_465 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_466 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_467 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_468 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_469 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_470 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_471 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_472 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_473 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_474 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_475 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_476 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_477 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_478 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_479 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_480 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_481 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_482 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_483 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_484 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_485 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_486 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_487 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_488 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_489 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_490 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_491 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_492 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_493 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_494 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_495 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_496 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_497 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_498 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_499 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_500 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_501 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_502 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_503 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_504 : run23 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_505 : run23 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_506 : run23 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_507 : run23 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_508 : run23 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_509 : run23 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_510 : run23 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem part23_511 : run23 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) = true := by
  decide +kernel

theorem blocks23 : ∀ i, run23 i = true :=
  (all_step (c := 8) _
    (all_step (c := 7) _
      (all_step (c := 6) _
        (all_step (c := 5) _
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_0)
                    (all_last _ part23_256))
                  (all_step (c := 0) _
                    (all_last _ part23_128)
                    (all_last _ part23_384)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_64)
                    (all_last _ part23_320))
                  (all_step (c := 0) _
                    (all_last _ part23_192)
                    (all_last _ part23_448))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_32)
                    (all_last _ part23_288))
                  (all_step (c := 0) _
                    (all_last _ part23_160)
                    (all_last _ part23_416)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_96)
                    (all_last _ part23_352))
                  (all_step (c := 0) _
                    (all_last _ part23_224)
                    (all_last _ part23_480)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_16)
                    (all_last _ part23_272))
                  (all_step (c := 0) _
                    (all_last _ part23_144)
                    (all_last _ part23_400)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_80)
                    (all_last _ part23_336))
                  (all_step (c := 0) _
                    (all_last _ part23_208)
                    (all_last _ part23_464))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_48)
                    (all_last _ part23_304))
                  (all_step (c := 0) _
                    (all_last _ part23_176)
                    (all_last _ part23_432)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_112)
                    (all_last _ part23_368))
                  (all_step (c := 0) _
                    (all_last _ part23_240)
                    (all_last _ part23_496))))))
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_8)
                    (all_last _ part23_264))
                  (all_step (c := 0) _
                    (all_last _ part23_136)
                    (all_last _ part23_392)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_72)
                    (all_last _ part23_328))
                  (all_step (c := 0) _
                    (all_last _ part23_200)
                    (all_last _ part23_456))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_40)
                    (all_last _ part23_296))
                  (all_step (c := 0) _
                    (all_last _ part23_168)
                    (all_last _ part23_424)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_104)
                    (all_last _ part23_360))
                  (all_step (c := 0) _
                    (all_last _ part23_232)
                    (all_last _ part23_488)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_24)
                    (all_last _ part23_280))
                  (all_step (c := 0) _
                    (all_last _ part23_152)
                    (all_last _ part23_408)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_88)
                    (all_last _ part23_344))
                  (all_step (c := 0) _
                    (all_last _ part23_216)
                    (all_last _ part23_472))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_56)
                    (all_last _ part23_312))
                  (all_step (c := 0) _
                    (all_last _ part23_184)
                    (all_last _ part23_440)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_120)
                    (all_last _ part23_376))
                  (all_step (c := 0) _
                    (all_last _ part23_248)
                    (all_last _ part23_504)))))))
        (all_step (c := 5) _
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_4)
                    (all_last _ part23_260))
                  (all_step (c := 0) _
                    (all_last _ part23_132)
                    (all_last _ part23_388)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_68)
                    (all_last _ part23_324))
                  (all_step (c := 0) _
                    (all_last _ part23_196)
                    (all_last _ part23_452))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_36)
                    (all_last _ part23_292))
                  (all_step (c := 0) _
                    (all_last _ part23_164)
                    (all_last _ part23_420)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_100)
                    (all_last _ part23_356))
                  (all_step (c := 0) _
                    (all_last _ part23_228)
                    (all_last _ part23_484)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_20)
                    (all_last _ part23_276))
                  (all_step (c := 0) _
                    (all_last _ part23_148)
                    (all_last _ part23_404)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_84)
                    (all_last _ part23_340))
                  (all_step (c := 0) _
                    (all_last _ part23_212)
                    (all_last _ part23_468))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_52)
                    (all_last _ part23_308))
                  (all_step (c := 0) _
                    (all_last _ part23_180)
                    (all_last _ part23_436)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_116)
                    (all_last _ part23_372))
                  (all_step (c := 0) _
                    (all_last _ part23_244)
                    (all_last _ part23_500))))))
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_12)
                    (all_last _ part23_268))
                  (all_step (c := 0) _
                    (all_last _ part23_140)
                    (all_last _ part23_396)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_76)
                    (all_last _ part23_332))
                  (all_step (c := 0) _
                    (all_last _ part23_204)
                    (all_last _ part23_460))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_44)
                    (all_last _ part23_300))
                  (all_step (c := 0) _
                    (all_last _ part23_172)
                    (all_last _ part23_428)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_108)
                    (all_last _ part23_364))
                  (all_step (c := 0) _
                    (all_last _ part23_236)
                    (all_last _ part23_492)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_28)
                    (all_last _ part23_284))
                  (all_step (c := 0) _
                    (all_last _ part23_156)
                    (all_last _ part23_412)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_92)
                    (all_last _ part23_348))
                  (all_step (c := 0) _
                    (all_last _ part23_220)
                    (all_last _ part23_476))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_60)
                    (all_last _ part23_316))
                  (all_step (c := 0) _
                    (all_last _ part23_188)
                    (all_last _ part23_444)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_124)
                    (all_last _ part23_380))
                  (all_step (c := 0) _
                    (all_last _ part23_252)
                    (all_last _ part23_508))))))))
      (all_step (c := 6) _
        (all_step (c := 5) _
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_2)
                    (all_last _ part23_258))
                  (all_step (c := 0) _
                    (all_last _ part23_130)
                    (all_last _ part23_386)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_66)
                    (all_last _ part23_322))
                  (all_step (c := 0) _
                    (all_last _ part23_194)
                    (all_last _ part23_450))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_34)
                    (all_last _ part23_290))
                  (all_step (c := 0) _
                    (all_last _ part23_162)
                    (all_last _ part23_418)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_98)
                    (all_last _ part23_354))
                  (all_step (c := 0) _
                    (all_last _ part23_226)
                    (all_last _ part23_482)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_18)
                    (all_last _ part23_274))
                  (all_step (c := 0) _
                    (all_last _ part23_146)
                    (all_last _ part23_402)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_82)
                    (all_last _ part23_338))
                  (all_step (c := 0) _
                    (all_last _ part23_210)
                    (all_last _ part23_466))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_50)
                    (all_last _ part23_306))
                  (all_step (c := 0) _
                    (all_last _ part23_178)
                    (all_last _ part23_434)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_114)
                    (all_last _ part23_370))
                  (all_step (c := 0) _
                    (all_last _ part23_242)
                    (all_last _ part23_498))))))
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_10)
                    (all_last _ part23_266))
                  (all_step (c := 0) _
                    (all_last _ part23_138)
                    (all_last _ part23_394)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_74)
                    (all_last _ part23_330))
                  (all_step (c := 0) _
                    (all_last _ part23_202)
                    (all_last _ part23_458))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_42)
                    (all_last _ part23_298))
                  (all_step (c := 0) _
                    (all_last _ part23_170)
                    (all_last _ part23_426)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_106)
                    (all_last _ part23_362))
                  (all_step (c := 0) _
                    (all_last _ part23_234)
                    (all_last _ part23_490)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_26)
                    (all_last _ part23_282))
                  (all_step (c := 0) _
                    (all_last _ part23_154)
                    (all_last _ part23_410)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_90)
                    (all_last _ part23_346))
                  (all_step (c := 0) _
                    (all_last _ part23_218)
                    (all_last _ part23_474))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_58)
                    (all_last _ part23_314))
                  (all_step (c := 0) _
                    (all_last _ part23_186)
                    (all_last _ part23_442)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_122)
                    (all_last _ part23_378))
                  (all_step (c := 0) _
                    (all_last _ part23_250)
                    (all_last _ part23_506)))))))
        (all_step (c := 5) _
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_6)
                    (all_last _ part23_262))
                  (all_step (c := 0) _
                    (all_last _ part23_134)
                    (all_last _ part23_390)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_70)
                    (all_last _ part23_326))
                  (all_step (c := 0) _
                    (all_last _ part23_198)
                    (all_last _ part23_454))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_38)
                    (all_last _ part23_294))
                  (all_step (c := 0) _
                    (all_last _ part23_166)
                    (all_last _ part23_422)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_102)
                    (all_last _ part23_358))
                  (all_step (c := 0) _
                    (all_last _ part23_230)
                    (all_last _ part23_486)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_22)
                    (all_last _ part23_278))
                  (all_step (c := 0) _
                    (all_last _ part23_150)
                    (all_last _ part23_406)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_86)
                    (all_last _ part23_342))
                  (all_step (c := 0) _
                    (all_last _ part23_214)
                    (all_last _ part23_470))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_54)
                    (all_last _ part23_310))
                  (all_step (c := 0) _
                    (all_last _ part23_182)
                    (all_last _ part23_438)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_118)
                    (all_last _ part23_374))
                  (all_step (c := 0) _
                    (all_last _ part23_246)
                    (all_last _ part23_502))))))
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_14)
                    (all_last _ part23_270))
                  (all_step (c := 0) _
                    (all_last _ part23_142)
                    (all_last _ part23_398)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_78)
                    (all_last _ part23_334))
                  (all_step (c := 0) _
                    (all_last _ part23_206)
                    (all_last _ part23_462))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_46)
                    (all_last _ part23_302))
                  (all_step (c := 0) _
                    (all_last _ part23_174)
                    (all_last _ part23_430)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_110)
                    (all_last _ part23_366))
                  (all_step (c := 0) _
                    (all_last _ part23_238)
                    (all_last _ part23_494)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_30)
                    (all_last _ part23_286))
                  (all_step (c := 0) _
                    (all_last _ part23_158)
                    (all_last _ part23_414)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_94)
                    (all_last _ part23_350))
                  (all_step (c := 0) _
                    (all_last _ part23_222)
                    (all_last _ part23_478))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_62)
                    (all_last _ part23_318))
                  (all_step (c := 0) _
                    (all_last _ part23_190)
                    (all_last _ part23_446)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_126)
                    (all_last _ part23_382))
                  (all_step (c := 0) _
                    (all_last _ part23_254)
                    (all_last _ part23_510)))))))))
    (all_step (c := 7) _
      (all_step (c := 6) _
        (all_step (c := 5) _
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_1)
                    (all_last _ part23_257))
                  (all_step (c := 0) _
                    (all_last _ part23_129)
                    (all_last _ part23_385)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_65)
                    (all_last _ part23_321))
                  (all_step (c := 0) _
                    (all_last _ part23_193)
                    (all_last _ part23_449))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_33)
                    (all_last _ part23_289))
                  (all_step (c := 0) _
                    (all_last _ part23_161)
                    (all_last _ part23_417)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_97)
                    (all_last _ part23_353))
                  (all_step (c := 0) _
                    (all_last _ part23_225)
                    (all_last _ part23_481)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_17)
                    (all_last _ part23_273))
                  (all_step (c := 0) _
                    (all_last _ part23_145)
                    (all_last _ part23_401)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_81)
                    (all_last _ part23_337))
                  (all_step (c := 0) _
                    (all_last _ part23_209)
                    (all_last _ part23_465))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_49)
                    (all_last _ part23_305))
                  (all_step (c := 0) _
                    (all_last _ part23_177)
                    (all_last _ part23_433)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_113)
                    (all_last _ part23_369))
                  (all_step (c := 0) _
                    (all_last _ part23_241)
                    (all_last _ part23_497))))))
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_9)
                    (all_last _ part23_265))
                  (all_step (c := 0) _
                    (all_last _ part23_137)
                    (all_last _ part23_393)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_73)
                    (all_last _ part23_329))
                  (all_step (c := 0) _
                    (all_last _ part23_201)
                    (all_last _ part23_457))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_41)
                    (all_last _ part23_297))
                  (all_step (c := 0) _
                    (all_last _ part23_169)
                    (all_last _ part23_425)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_105)
                    (all_last _ part23_361))
                  (all_step (c := 0) _
                    (all_last _ part23_233)
                    (all_last _ part23_489)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_25)
                    (all_last _ part23_281))
                  (all_step (c := 0) _
                    (all_last _ part23_153)
                    (all_last _ part23_409)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_89)
                    (all_last _ part23_345))
                  (all_step (c := 0) _
                    (all_last _ part23_217)
                    (all_last _ part23_473))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_57)
                    (all_last _ part23_313))
                  (all_step (c := 0) _
                    (all_last _ part23_185)
                    (all_last _ part23_441)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_121)
                    (all_last _ part23_377))
                  (all_step (c := 0) _
                    (all_last _ part23_249)
                    (all_last _ part23_505)))))))
        (all_step (c := 5) _
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_5)
                    (all_last _ part23_261))
                  (all_step (c := 0) _
                    (all_last _ part23_133)
                    (all_last _ part23_389)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_69)
                    (all_last _ part23_325))
                  (all_step (c := 0) _
                    (all_last _ part23_197)
                    (all_last _ part23_453))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_37)
                    (all_last _ part23_293))
                  (all_step (c := 0) _
                    (all_last _ part23_165)
                    (all_last _ part23_421)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_101)
                    (all_last _ part23_357))
                  (all_step (c := 0) _
                    (all_last _ part23_229)
                    (all_last _ part23_485)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_21)
                    (all_last _ part23_277))
                  (all_step (c := 0) _
                    (all_last _ part23_149)
                    (all_last _ part23_405)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_85)
                    (all_last _ part23_341))
                  (all_step (c := 0) _
                    (all_last _ part23_213)
                    (all_last _ part23_469))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_53)
                    (all_last _ part23_309))
                  (all_step (c := 0) _
                    (all_last _ part23_181)
                    (all_last _ part23_437)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_117)
                    (all_last _ part23_373))
                  (all_step (c := 0) _
                    (all_last _ part23_245)
                    (all_last _ part23_501))))))
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_13)
                    (all_last _ part23_269))
                  (all_step (c := 0) _
                    (all_last _ part23_141)
                    (all_last _ part23_397)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_77)
                    (all_last _ part23_333))
                  (all_step (c := 0) _
                    (all_last _ part23_205)
                    (all_last _ part23_461))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_45)
                    (all_last _ part23_301))
                  (all_step (c := 0) _
                    (all_last _ part23_173)
                    (all_last _ part23_429)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_109)
                    (all_last _ part23_365))
                  (all_step (c := 0) _
                    (all_last _ part23_237)
                    (all_last _ part23_493)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_29)
                    (all_last _ part23_285))
                  (all_step (c := 0) _
                    (all_last _ part23_157)
                    (all_last _ part23_413)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_93)
                    (all_last _ part23_349))
                  (all_step (c := 0) _
                    (all_last _ part23_221)
                    (all_last _ part23_477))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_61)
                    (all_last _ part23_317))
                  (all_step (c := 0) _
                    (all_last _ part23_189)
                    (all_last _ part23_445)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_125)
                    (all_last _ part23_381))
                  (all_step (c := 0) _
                    (all_last _ part23_253)
                    (all_last _ part23_509))))))))
      (all_step (c := 6) _
        (all_step (c := 5) _
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_3)
                    (all_last _ part23_259))
                  (all_step (c := 0) _
                    (all_last _ part23_131)
                    (all_last _ part23_387)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_67)
                    (all_last _ part23_323))
                  (all_step (c := 0) _
                    (all_last _ part23_195)
                    (all_last _ part23_451))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_35)
                    (all_last _ part23_291))
                  (all_step (c := 0) _
                    (all_last _ part23_163)
                    (all_last _ part23_419)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_99)
                    (all_last _ part23_355))
                  (all_step (c := 0) _
                    (all_last _ part23_227)
                    (all_last _ part23_483)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_19)
                    (all_last _ part23_275))
                  (all_step (c := 0) _
                    (all_last _ part23_147)
                    (all_last _ part23_403)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_83)
                    (all_last _ part23_339))
                  (all_step (c := 0) _
                    (all_last _ part23_211)
                    (all_last _ part23_467))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_51)
                    (all_last _ part23_307))
                  (all_step (c := 0) _
                    (all_last _ part23_179)
                    (all_last _ part23_435)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_115)
                    (all_last _ part23_371))
                  (all_step (c := 0) _
                    (all_last _ part23_243)
                    (all_last _ part23_499))))))
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_11)
                    (all_last _ part23_267))
                  (all_step (c := 0) _
                    (all_last _ part23_139)
                    (all_last _ part23_395)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_75)
                    (all_last _ part23_331))
                  (all_step (c := 0) _
                    (all_last _ part23_203)
                    (all_last _ part23_459))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_43)
                    (all_last _ part23_299))
                  (all_step (c := 0) _
                    (all_last _ part23_171)
                    (all_last _ part23_427)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_107)
                    (all_last _ part23_363))
                  (all_step (c := 0) _
                    (all_last _ part23_235)
                    (all_last _ part23_491)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_27)
                    (all_last _ part23_283))
                  (all_step (c := 0) _
                    (all_last _ part23_155)
                    (all_last _ part23_411)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_91)
                    (all_last _ part23_347))
                  (all_step (c := 0) _
                    (all_last _ part23_219)
                    (all_last _ part23_475))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_59)
                    (all_last _ part23_315))
                  (all_step (c := 0) _
                    (all_last _ part23_187)
                    (all_last _ part23_443)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_123)
                    (all_last _ part23_379))
                  (all_step (c := 0) _
                    (all_last _ part23_251)
                    (all_last _ part23_507)))))))
        (all_step (c := 5) _
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_7)
                    (all_last _ part23_263))
                  (all_step (c := 0) _
                    (all_last _ part23_135)
                    (all_last _ part23_391)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_71)
                    (all_last _ part23_327))
                  (all_step (c := 0) _
                    (all_last _ part23_199)
                    (all_last _ part23_455))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_39)
                    (all_last _ part23_295))
                  (all_step (c := 0) _
                    (all_last _ part23_167)
                    (all_last _ part23_423)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_103)
                    (all_last _ part23_359))
                  (all_step (c := 0) _
                    (all_last _ part23_231)
                    (all_last _ part23_487)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_23)
                    (all_last _ part23_279))
                  (all_step (c := 0) _
                    (all_last _ part23_151)
                    (all_last _ part23_407)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_87)
                    (all_last _ part23_343))
                  (all_step (c := 0) _
                    (all_last _ part23_215)
                    (all_last _ part23_471))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_55)
                    (all_last _ part23_311))
                  (all_step (c := 0) _
                    (all_last _ part23_183)
                    (all_last _ part23_439)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_119)
                    (all_last _ part23_375))
                  (all_step (c := 0) _
                    (all_last _ part23_247)
                    (all_last _ part23_503))))))
          (all_step (c := 4) _
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_15)
                    (all_last _ part23_271))
                  (all_step (c := 0) _
                    (all_last _ part23_143)
                    (all_last _ part23_399)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_79)
                    (all_last _ part23_335))
                  (all_step (c := 0) _
                    (all_last _ part23_207)
                    (all_last _ part23_463))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_47)
                    (all_last _ part23_303))
                  (all_step (c := 0) _
                    (all_last _ part23_175)
                    (all_last _ part23_431)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_111)
                    (all_last _ part23_367))
                  (all_step (c := 0) _
                    (all_last _ part23_239)
                    (all_last _ part23_495)))))
            (all_step (c := 3) _
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_31)
                    (all_last _ part23_287))
                  (all_step (c := 0) _
                    (all_last _ part23_159)
                    (all_last _ part23_415)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_95)
                    (all_last _ part23_351))
                  (all_step (c := 0) _
                    (all_last _ part23_223)
                    (all_last _ part23_479))))
              (all_step (c := 2) _
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_63)
                    (all_last _ part23_319))
                  (all_step (c := 0) _
                    (all_last _ part23_191)
                    (all_last _ part23_447)))
                (all_step (c := 1) _
                  (all_step (c := 0) _
                    (all_last _ part23_127)
                    (all_last _ part23_383))
                  (all_step (c := 0) _
                    (all_last _ part23_255)
                    (all_last _ part23_511))))))))))

theorem groupRoot23 : Enclosed 23 19953373174076499632263372645 131072 :=
  of_blocks (k := 14) (c := 9) (V := grid23.Y) (R := grid23.J) scalar23 blocks23

end
end Theory.KitaevCut.CutBits
