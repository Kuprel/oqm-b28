import CutBlocksData

/-!
# A simple positive root for the cut with 24 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.CutBits
noncomputable section

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  putInputs (source.parent.getD ".") 14 10
    19730767066518441448944702418 131072 10000000000000000000000000000 `Theory.KitaevCut.CutBits.grid24

theorem scalar24 : scalarTest 14 10 19730767066518441448944702418 131072 10000000000000000000000000000
    grid24.X grid24.Z = true := by decide +kernel

noncomputable def run24 : Cube 10 → Bool :=
  blockTest 14 10 19730767066518441448944702418 131072 10000000000000000000000000000
    grid24.X grid24.Y grid24.Z grid24.J

theorem part24_0 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_1 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_2 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_3 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_4 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_5 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_6 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_7 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_8 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_9 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_10 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_11 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_12 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_13 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_14 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_15 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_16 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_17 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_18 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_19 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_20 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_21 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_22 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_23 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_24 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_25 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_26 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_27 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_28 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_29 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_30 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_31 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_32 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_33 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_34 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_35 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_36 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_37 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_38 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_39 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_40 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_41 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_42 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_43 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_44 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_45 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_46 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_47 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_48 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_49 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_50 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_51 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_52 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_53 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_54 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_55 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_56 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_57 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_58 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_59 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_60 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_61 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_62 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_63 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_64 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_65 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_66 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_67 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_68 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_69 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_70 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_71 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_72 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_73 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_74 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_75 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_76 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_77 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_78 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_79 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_80 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_81 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_82 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_83 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_84 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_85 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_86 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_87 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_88 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_89 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_90 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_91 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_92 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_93 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_94 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_95 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_96 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_97 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_98 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_99 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_100 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_101 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_102 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_103 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_104 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_105 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_106 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_107 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_108 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_109 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_110 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_111 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_112 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_113 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_114 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_115 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_116 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_117 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_118 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_119 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_120 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_121 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_122 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_123 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_124 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_125 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_126 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_127 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_128 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_129 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_130 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_131 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_132 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_133 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_134 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_135 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_136 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_137 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_138 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_139 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_140 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_141 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_142 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_143 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_144 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_145 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_146 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_147 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_148 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_149 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_150 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_151 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_152 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_153 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_154 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_155 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_156 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_157 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_158 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_159 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_160 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_161 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_162 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_163 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_164 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_165 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_166 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_167 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_168 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_169 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_170 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_171 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_172 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_173 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_174 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_175 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_176 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_177 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_178 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_179 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_180 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_181 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_182 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_183 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_184 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_185 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_186 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_187 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_188 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_189 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_190 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_191 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_192 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_193 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_194 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_195 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_196 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_197 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_198 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_199 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_200 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_201 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_202 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_203 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_204 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_205 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_206 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_207 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_208 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_209 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_210 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_211 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_212 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_213 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_214 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_215 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_216 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_217 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_218 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_219 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_220 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_221 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_222 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_223 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_224 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_225 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_226 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_227 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_228 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_229 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_230 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_231 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_232 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_233 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_234 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_235 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_236 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_237 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_238 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_239 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_240 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_241 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_242 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_243 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_244 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_245 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_246 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_247 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_248 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_249 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_250 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_251 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_252 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_253 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_254 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_255 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_256 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_257 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_258 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_259 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_260 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_261 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_262 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_263 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_264 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_265 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_266 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_267 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_268 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_269 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_270 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_271 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_272 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_273 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_274 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_275 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_276 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_277 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_278 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_279 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_280 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_281 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_282 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_283 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_284 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_285 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_286 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_287 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_288 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_289 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_290 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_291 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_292 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_293 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_294 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_295 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_296 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_297 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_298 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_299 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_300 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_301 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_302 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_303 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_304 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_305 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_306 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_307 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_308 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_309 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_310 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_311 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_312 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_313 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_314 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_315 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_316 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_317 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_318 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_319 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_320 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_321 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_322 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_323 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_324 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_325 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_326 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_327 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_328 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_329 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_330 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_331 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_332 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_333 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_334 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_335 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_336 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_337 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_338 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_339 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_340 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_341 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_342 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_343 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_344 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_345 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_346 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_347 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_348 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_349 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_350 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_351 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_352 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_353 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_354 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_355 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_356 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_357 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_358 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_359 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_360 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_361 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_362 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_363 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_364 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_365 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_366 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_367 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_368 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_369 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_370 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_371 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_372 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_373 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_374 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_375 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_376 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_377 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_378 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_379 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_380 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_381 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_382 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_383 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_384 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_385 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_386 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_387 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_388 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_389 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_390 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_391 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_392 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_393 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_394 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_395 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_396 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_397 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_398 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_399 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_400 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_401 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_402 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_403 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_404 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_405 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_406 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_407 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_408 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_409 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_410 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_411 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_412 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_413 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_414 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_415 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_416 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_417 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_418 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_419 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_420 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_421 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_422 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_423 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_424 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_425 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_426 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_427 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_428 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_429 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_430 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_431 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_432 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_433 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_434 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_435 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_436 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_437 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_438 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_439 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_440 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_441 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_442 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_443 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_444 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_445 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_446 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_447 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_448 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_449 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_450 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_451 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_452 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_453 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_454 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_455 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_456 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_457 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_458 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_459 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_460 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_461 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_462 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_463 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_464 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_465 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_466 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_467 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_468 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_469 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_470 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_471 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_472 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_473 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_474 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_475 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_476 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_477 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_478 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_479 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_480 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_481 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_482 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_483 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_484 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_485 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_486 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_487 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_488 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_489 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_490 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_491 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_492 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_493 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_494 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_495 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_496 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_497 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_498 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_499 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_500 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_501 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_502 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_503 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_504 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_505 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_506 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_507 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_508 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_509 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_510 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_511 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) = true := by
  decide +kernel

theorem part24_512 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_513 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_514 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_515 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_516 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_517 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_518 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_519 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_520 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_521 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_522 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_523 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_524 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_525 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_526 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_527 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_528 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_529 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_530 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_531 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_532 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_533 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_534 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_535 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_536 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_537 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_538 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_539 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_540 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_541 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_542 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_543 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_544 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_545 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_546 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_547 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_548 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_549 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_550 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_551 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_552 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_553 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_554 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_555 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_556 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_557 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_558 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_559 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_560 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_561 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_562 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_563 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_564 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_565 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_566 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_567 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_568 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_569 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_570 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_571 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_572 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_573 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_574 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_575 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_576 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_577 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_578 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_579 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_580 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_581 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_582 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_583 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_584 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_585 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_586 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_587 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_588 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_589 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_590 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_591 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_592 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_593 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_594 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_595 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_596 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_597 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_598 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_599 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_600 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_601 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_602 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_603 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_604 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_605 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_606 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_607 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_608 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_609 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_610 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_611 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_612 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_613 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_614 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_615 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_616 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_617 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_618 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_619 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_620 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_621 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_622 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_623 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_624 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_625 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_626 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_627 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_628 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_629 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_630 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_631 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_632 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_633 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_634 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_635 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_636 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_637 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_638 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_639 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_640 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_641 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_642 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_643 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_644 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_645 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_646 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_647 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_648 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_649 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_650 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_651 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_652 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_653 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_654 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_655 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_656 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_657 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_658 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_659 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_660 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_661 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_662 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_663 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_664 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_665 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_666 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_667 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_668 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_669 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_670 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_671 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_672 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_673 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_674 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_675 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_676 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_677 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_678 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_679 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_680 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_681 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_682 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_683 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_684 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_685 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_686 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_687 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_688 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_689 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_690 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_691 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_692 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_693 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_694 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_695 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_696 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_697 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_698 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_699 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_700 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_701 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_702 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_703 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_704 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_705 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_706 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_707 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_708 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_709 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_710 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_711 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_712 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_713 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_714 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_715 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_716 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_717 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_718 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_719 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_720 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_721 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_722 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_723 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_724 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_725 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_726 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_727 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_728 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_729 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_730 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_731 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_732 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_733 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_734 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_735 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_736 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_737 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_738 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_739 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_740 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_741 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_742 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_743 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_744 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_745 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_746 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_747 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_748 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_749 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_750 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_751 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_752 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_753 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_754 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_755 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_756 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_757 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_758 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_759 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_760 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_761 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_762 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_763 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_764 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_765 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_766 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_767 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_768 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_769 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_770 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_771 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_772 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_773 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_774 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_775 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_776 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_777 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_778 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_779 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_780 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_781 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_782 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_783 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_784 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_785 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_786 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_787 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_788 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_789 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_790 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_791 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_792 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_793 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_794 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_795 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_796 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_797 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_798 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_799 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_800 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_801 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_802 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_803 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_804 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_805 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_806 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_807 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_808 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_809 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_810 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_811 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_812 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_813 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_814 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_815 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_816 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_817 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_818 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_819 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_820 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_821 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_822 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_823 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_824 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_825 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_826 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_827 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_828 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_829 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_830 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_831 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_832 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_833 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_834 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_835 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_836 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_837 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_838 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_839 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_840 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_841 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_842 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_843 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_844 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_845 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_846 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_847 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_848 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_849 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_850 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_851 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_852 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_853 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_854 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_855 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_856 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_857 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_858 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_859 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_860 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_861 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_862 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_863 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_864 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_865 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_866 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_867 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_868 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_869 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_870 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_871 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_872 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_873 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_874 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_875 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_876 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_877 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_878 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_879 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_880 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_881 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_882 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_883 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_884 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_885 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_886 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_887 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_888 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_889 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_890 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_891 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_892 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_893 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_894 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_895 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_896 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_897 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_898 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_899 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_900 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_901 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_902 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_903 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_904 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_905 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_906 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_907 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_908 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_909 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_910 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_911 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_912 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_913 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_914 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_915 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_916 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_917 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_918 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_919 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_920 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_921 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_922 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_923 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_924 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_925 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_926 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_927 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_928 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_929 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_930 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_931 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_932 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_933 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_934 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_935 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_936 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_937 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_938 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_939 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_940 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_941 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_942 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_943 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_944 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_945 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_946 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_947 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_948 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_949 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_950 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_951 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_952 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_953 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_954 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_955 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_956 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_957 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_958 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_959 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_960 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_961 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_962 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_963 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_964 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_965 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_966 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_967 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_968 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_969 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_970 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_971 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_972 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_973 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_974 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_975 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_976 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_977 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_978 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_979 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_980 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_981 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_982 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_983 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_984 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_985 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_986 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_987 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_988 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_989 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_990 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_991 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_992 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_993 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_994 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_995 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_996 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_997 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_998 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_999 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1000 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1001 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1002 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1003 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1004 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1005 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1006 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1007 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1008 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1009 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1010 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1011 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1012 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1013 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1014 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1015 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1016 : run24 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1017 : run24 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1018 : run24 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1019 : run24 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1020 : run24 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1021 : run24 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1022 : run24 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem part24_1023 : run24 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) = true := by
  decide +kernel

theorem blocks24 : ∀ i, run24 i = true :=
  (all_step (c := 9) _
    (all_step (c := 8) _
      (all_step (c := 7) _
        (all_step (c := 6) _
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_0)
                      (all_last _ part24_512))
                    (all_step (c := 0) _
                      (all_last _ part24_256)
                      (all_last _ part24_768)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_128)
                      (all_last _ part24_640))
                    (all_step (c := 0) _
                      (all_last _ part24_384)
                      (all_last _ part24_896))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_64)
                      (all_last _ part24_576))
                    (all_step (c := 0) _
                      (all_last _ part24_320)
                      (all_last _ part24_832)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_192)
                      (all_last _ part24_704))
                    (all_step (c := 0) _
                      (all_last _ part24_448)
                      (all_last _ part24_960)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_32)
                      (all_last _ part24_544))
                    (all_step (c := 0) _
                      (all_last _ part24_288)
                      (all_last _ part24_800)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_160)
                      (all_last _ part24_672))
                    (all_step (c := 0) _
                      (all_last _ part24_416)
                      (all_last _ part24_928))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_96)
                      (all_last _ part24_608))
                    (all_step (c := 0) _
                      (all_last _ part24_352)
                      (all_last _ part24_864)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_224)
                      (all_last _ part24_736))
                    (all_step (c := 0) _
                      (all_last _ part24_480)
                      (all_last _ part24_992))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_16)
                      (all_last _ part24_528))
                    (all_step (c := 0) _
                      (all_last _ part24_272)
                      (all_last _ part24_784)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_144)
                      (all_last _ part24_656))
                    (all_step (c := 0) _
                      (all_last _ part24_400)
                      (all_last _ part24_912))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_80)
                      (all_last _ part24_592))
                    (all_step (c := 0) _
                      (all_last _ part24_336)
                      (all_last _ part24_848)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_208)
                      (all_last _ part24_720))
                    (all_step (c := 0) _
                      (all_last _ part24_464)
                      (all_last _ part24_976)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_48)
                      (all_last _ part24_560))
                    (all_step (c := 0) _
                      (all_last _ part24_304)
                      (all_last _ part24_816)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_176)
                      (all_last _ part24_688))
                    (all_step (c := 0) _
                      (all_last _ part24_432)
                      (all_last _ part24_944))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_112)
                      (all_last _ part24_624))
                    (all_step (c := 0) _
                      (all_last _ part24_368)
                      (all_last _ part24_880)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_240)
                      (all_last _ part24_752))
                    (all_step (c := 0) _
                      (all_last _ part24_496)
                      (all_last _ part24_1008)))))))
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_8)
                      (all_last _ part24_520))
                    (all_step (c := 0) _
                      (all_last _ part24_264)
                      (all_last _ part24_776)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_136)
                      (all_last _ part24_648))
                    (all_step (c := 0) _
                      (all_last _ part24_392)
                      (all_last _ part24_904))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_72)
                      (all_last _ part24_584))
                    (all_step (c := 0) _
                      (all_last _ part24_328)
                      (all_last _ part24_840)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_200)
                      (all_last _ part24_712))
                    (all_step (c := 0) _
                      (all_last _ part24_456)
                      (all_last _ part24_968)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_40)
                      (all_last _ part24_552))
                    (all_step (c := 0) _
                      (all_last _ part24_296)
                      (all_last _ part24_808)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_168)
                      (all_last _ part24_680))
                    (all_step (c := 0) _
                      (all_last _ part24_424)
                      (all_last _ part24_936))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_104)
                      (all_last _ part24_616))
                    (all_step (c := 0) _
                      (all_last _ part24_360)
                      (all_last _ part24_872)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_232)
                      (all_last _ part24_744))
                    (all_step (c := 0) _
                      (all_last _ part24_488)
                      (all_last _ part24_1000))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_24)
                      (all_last _ part24_536))
                    (all_step (c := 0) _
                      (all_last _ part24_280)
                      (all_last _ part24_792)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_152)
                      (all_last _ part24_664))
                    (all_step (c := 0) _
                      (all_last _ part24_408)
                      (all_last _ part24_920))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_88)
                      (all_last _ part24_600))
                    (all_step (c := 0) _
                      (all_last _ part24_344)
                      (all_last _ part24_856)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_216)
                      (all_last _ part24_728))
                    (all_step (c := 0) _
                      (all_last _ part24_472)
                      (all_last _ part24_984)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_56)
                      (all_last _ part24_568))
                    (all_step (c := 0) _
                      (all_last _ part24_312)
                      (all_last _ part24_824)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_184)
                      (all_last _ part24_696))
                    (all_step (c := 0) _
                      (all_last _ part24_440)
                      (all_last _ part24_952))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_120)
                      (all_last _ part24_632))
                    (all_step (c := 0) _
                      (all_last _ part24_376)
                      (all_last _ part24_888)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_248)
                      (all_last _ part24_760))
                    (all_step (c := 0) _
                      (all_last _ part24_504)
                      (all_last _ part24_1016))))))))
        (all_step (c := 6) _
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_4)
                      (all_last _ part24_516))
                    (all_step (c := 0) _
                      (all_last _ part24_260)
                      (all_last _ part24_772)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_132)
                      (all_last _ part24_644))
                    (all_step (c := 0) _
                      (all_last _ part24_388)
                      (all_last _ part24_900))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_68)
                      (all_last _ part24_580))
                    (all_step (c := 0) _
                      (all_last _ part24_324)
                      (all_last _ part24_836)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_196)
                      (all_last _ part24_708))
                    (all_step (c := 0) _
                      (all_last _ part24_452)
                      (all_last _ part24_964)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_36)
                      (all_last _ part24_548))
                    (all_step (c := 0) _
                      (all_last _ part24_292)
                      (all_last _ part24_804)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_164)
                      (all_last _ part24_676))
                    (all_step (c := 0) _
                      (all_last _ part24_420)
                      (all_last _ part24_932))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_100)
                      (all_last _ part24_612))
                    (all_step (c := 0) _
                      (all_last _ part24_356)
                      (all_last _ part24_868)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_228)
                      (all_last _ part24_740))
                    (all_step (c := 0) _
                      (all_last _ part24_484)
                      (all_last _ part24_996))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_20)
                      (all_last _ part24_532))
                    (all_step (c := 0) _
                      (all_last _ part24_276)
                      (all_last _ part24_788)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_148)
                      (all_last _ part24_660))
                    (all_step (c := 0) _
                      (all_last _ part24_404)
                      (all_last _ part24_916))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_84)
                      (all_last _ part24_596))
                    (all_step (c := 0) _
                      (all_last _ part24_340)
                      (all_last _ part24_852)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_212)
                      (all_last _ part24_724))
                    (all_step (c := 0) _
                      (all_last _ part24_468)
                      (all_last _ part24_980)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_52)
                      (all_last _ part24_564))
                    (all_step (c := 0) _
                      (all_last _ part24_308)
                      (all_last _ part24_820)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_180)
                      (all_last _ part24_692))
                    (all_step (c := 0) _
                      (all_last _ part24_436)
                      (all_last _ part24_948))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_116)
                      (all_last _ part24_628))
                    (all_step (c := 0) _
                      (all_last _ part24_372)
                      (all_last _ part24_884)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_244)
                      (all_last _ part24_756))
                    (all_step (c := 0) _
                      (all_last _ part24_500)
                      (all_last _ part24_1012)))))))
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_12)
                      (all_last _ part24_524))
                    (all_step (c := 0) _
                      (all_last _ part24_268)
                      (all_last _ part24_780)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_140)
                      (all_last _ part24_652))
                    (all_step (c := 0) _
                      (all_last _ part24_396)
                      (all_last _ part24_908))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_76)
                      (all_last _ part24_588))
                    (all_step (c := 0) _
                      (all_last _ part24_332)
                      (all_last _ part24_844)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_204)
                      (all_last _ part24_716))
                    (all_step (c := 0) _
                      (all_last _ part24_460)
                      (all_last _ part24_972)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_44)
                      (all_last _ part24_556))
                    (all_step (c := 0) _
                      (all_last _ part24_300)
                      (all_last _ part24_812)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_172)
                      (all_last _ part24_684))
                    (all_step (c := 0) _
                      (all_last _ part24_428)
                      (all_last _ part24_940))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_108)
                      (all_last _ part24_620))
                    (all_step (c := 0) _
                      (all_last _ part24_364)
                      (all_last _ part24_876)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_236)
                      (all_last _ part24_748))
                    (all_step (c := 0) _
                      (all_last _ part24_492)
                      (all_last _ part24_1004))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_28)
                      (all_last _ part24_540))
                    (all_step (c := 0) _
                      (all_last _ part24_284)
                      (all_last _ part24_796)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_156)
                      (all_last _ part24_668))
                    (all_step (c := 0) _
                      (all_last _ part24_412)
                      (all_last _ part24_924))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_92)
                      (all_last _ part24_604))
                    (all_step (c := 0) _
                      (all_last _ part24_348)
                      (all_last _ part24_860)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_220)
                      (all_last _ part24_732))
                    (all_step (c := 0) _
                      (all_last _ part24_476)
                      (all_last _ part24_988)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_60)
                      (all_last _ part24_572))
                    (all_step (c := 0) _
                      (all_last _ part24_316)
                      (all_last _ part24_828)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_188)
                      (all_last _ part24_700))
                    (all_step (c := 0) _
                      (all_last _ part24_444)
                      (all_last _ part24_956))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_124)
                      (all_last _ part24_636))
                    (all_step (c := 0) _
                      (all_last _ part24_380)
                      (all_last _ part24_892)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_252)
                      (all_last _ part24_764))
                    (all_step (c := 0) _
                      (all_last _ part24_508)
                      (all_last _ part24_1020)))))))))
      (all_step (c := 7) _
        (all_step (c := 6) _
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_2)
                      (all_last _ part24_514))
                    (all_step (c := 0) _
                      (all_last _ part24_258)
                      (all_last _ part24_770)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_130)
                      (all_last _ part24_642))
                    (all_step (c := 0) _
                      (all_last _ part24_386)
                      (all_last _ part24_898))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_66)
                      (all_last _ part24_578))
                    (all_step (c := 0) _
                      (all_last _ part24_322)
                      (all_last _ part24_834)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_194)
                      (all_last _ part24_706))
                    (all_step (c := 0) _
                      (all_last _ part24_450)
                      (all_last _ part24_962)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_34)
                      (all_last _ part24_546))
                    (all_step (c := 0) _
                      (all_last _ part24_290)
                      (all_last _ part24_802)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_162)
                      (all_last _ part24_674))
                    (all_step (c := 0) _
                      (all_last _ part24_418)
                      (all_last _ part24_930))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_98)
                      (all_last _ part24_610))
                    (all_step (c := 0) _
                      (all_last _ part24_354)
                      (all_last _ part24_866)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_226)
                      (all_last _ part24_738))
                    (all_step (c := 0) _
                      (all_last _ part24_482)
                      (all_last _ part24_994))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_18)
                      (all_last _ part24_530))
                    (all_step (c := 0) _
                      (all_last _ part24_274)
                      (all_last _ part24_786)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_146)
                      (all_last _ part24_658))
                    (all_step (c := 0) _
                      (all_last _ part24_402)
                      (all_last _ part24_914))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_82)
                      (all_last _ part24_594))
                    (all_step (c := 0) _
                      (all_last _ part24_338)
                      (all_last _ part24_850)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_210)
                      (all_last _ part24_722))
                    (all_step (c := 0) _
                      (all_last _ part24_466)
                      (all_last _ part24_978)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_50)
                      (all_last _ part24_562))
                    (all_step (c := 0) _
                      (all_last _ part24_306)
                      (all_last _ part24_818)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_178)
                      (all_last _ part24_690))
                    (all_step (c := 0) _
                      (all_last _ part24_434)
                      (all_last _ part24_946))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_114)
                      (all_last _ part24_626))
                    (all_step (c := 0) _
                      (all_last _ part24_370)
                      (all_last _ part24_882)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_242)
                      (all_last _ part24_754))
                    (all_step (c := 0) _
                      (all_last _ part24_498)
                      (all_last _ part24_1010)))))))
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_10)
                      (all_last _ part24_522))
                    (all_step (c := 0) _
                      (all_last _ part24_266)
                      (all_last _ part24_778)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_138)
                      (all_last _ part24_650))
                    (all_step (c := 0) _
                      (all_last _ part24_394)
                      (all_last _ part24_906))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_74)
                      (all_last _ part24_586))
                    (all_step (c := 0) _
                      (all_last _ part24_330)
                      (all_last _ part24_842)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_202)
                      (all_last _ part24_714))
                    (all_step (c := 0) _
                      (all_last _ part24_458)
                      (all_last _ part24_970)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_42)
                      (all_last _ part24_554))
                    (all_step (c := 0) _
                      (all_last _ part24_298)
                      (all_last _ part24_810)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_170)
                      (all_last _ part24_682))
                    (all_step (c := 0) _
                      (all_last _ part24_426)
                      (all_last _ part24_938))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_106)
                      (all_last _ part24_618))
                    (all_step (c := 0) _
                      (all_last _ part24_362)
                      (all_last _ part24_874)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_234)
                      (all_last _ part24_746))
                    (all_step (c := 0) _
                      (all_last _ part24_490)
                      (all_last _ part24_1002))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_26)
                      (all_last _ part24_538))
                    (all_step (c := 0) _
                      (all_last _ part24_282)
                      (all_last _ part24_794)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_154)
                      (all_last _ part24_666))
                    (all_step (c := 0) _
                      (all_last _ part24_410)
                      (all_last _ part24_922))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_90)
                      (all_last _ part24_602))
                    (all_step (c := 0) _
                      (all_last _ part24_346)
                      (all_last _ part24_858)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_218)
                      (all_last _ part24_730))
                    (all_step (c := 0) _
                      (all_last _ part24_474)
                      (all_last _ part24_986)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_58)
                      (all_last _ part24_570))
                    (all_step (c := 0) _
                      (all_last _ part24_314)
                      (all_last _ part24_826)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_186)
                      (all_last _ part24_698))
                    (all_step (c := 0) _
                      (all_last _ part24_442)
                      (all_last _ part24_954))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_122)
                      (all_last _ part24_634))
                    (all_step (c := 0) _
                      (all_last _ part24_378)
                      (all_last _ part24_890)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_250)
                      (all_last _ part24_762))
                    (all_step (c := 0) _
                      (all_last _ part24_506)
                      (all_last _ part24_1018))))))))
        (all_step (c := 6) _
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_6)
                      (all_last _ part24_518))
                    (all_step (c := 0) _
                      (all_last _ part24_262)
                      (all_last _ part24_774)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_134)
                      (all_last _ part24_646))
                    (all_step (c := 0) _
                      (all_last _ part24_390)
                      (all_last _ part24_902))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_70)
                      (all_last _ part24_582))
                    (all_step (c := 0) _
                      (all_last _ part24_326)
                      (all_last _ part24_838)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_198)
                      (all_last _ part24_710))
                    (all_step (c := 0) _
                      (all_last _ part24_454)
                      (all_last _ part24_966)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_38)
                      (all_last _ part24_550))
                    (all_step (c := 0) _
                      (all_last _ part24_294)
                      (all_last _ part24_806)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_166)
                      (all_last _ part24_678))
                    (all_step (c := 0) _
                      (all_last _ part24_422)
                      (all_last _ part24_934))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_102)
                      (all_last _ part24_614))
                    (all_step (c := 0) _
                      (all_last _ part24_358)
                      (all_last _ part24_870)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_230)
                      (all_last _ part24_742))
                    (all_step (c := 0) _
                      (all_last _ part24_486)
                      (all_last _ part24_998))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_22)
                      (all_last _ part24_534))
                    (all_step (c := 0) _
                      (all_last _ part24_278)
                      (all_last _ part24_790)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_150)
                      (all_last _ part24_662))
                    (all_step (c := 0) _
                      (all_last _ part24_406)
                      (all_last _ part24_918))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_86)
                      (all_last _ part24_598))
                    (all_step (c := 0) _
                      (all_last _ part24_342)
                      (all_last _ part24_854)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_214)
                      (all_last _ part24_726))
                    (all_step (c := 0) _
                      (all_last _ part24_470)
                      (all_last _ part24_982)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_54)
                      (all_last _ part24_566))
                    (all_step (c := 0) _
                      (all_last _ part24_310)
                      (all_last _ part24_822)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_182)
                      (all_last _ part24_694))
                    (all_step (c := 0) _
                      (all_last _ part24_438)
                      (all_last _ part24_950))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_118)
                      (all_last _ part24_630))
                    (all_step (c := 0) _
                      (all_last _ part24_374)
                      (all_last _ part24_886)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_246)
                      (all_last _ part24_758))
                    (all_step (c := 0) _
                      (all_last _ part24_502)
                      (all_last _ part24_1014)))))))
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_14)
                      (all_last _ part24_526))
                    (all_step (c := 0) _
                      (all_last _ part24_270)
                      (all_last _ part24_782)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_142)
                      (all_last _ part24_654))
                    (all_step (c := 0) _
                      (all_last _ part24_398)
                      (all_last _ part24_910))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_78)
                      (all_last _ part24_590))
                    (all_step (c := 0) _
                      (all_last _ part24_334)
                      (all_last _ part24_846)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_206)
                      (all_last _ part24_718))
                    (all_step (c := 0) _
                      (all_last _ part24_462)
                      (all_last _ part24_974)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_46)
                      (all_last _ part24_558))
                    (all_step (c := 0) _
                      (all_last _ part24_302)
                      (all_last _ part24_814)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_174)
                      (all_last _ part24_686))
                    (all_step (c := 0) _
                      (all_last _ part24_430)
                      (all_last _ part24_942))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_110)
                      (all_last _ part24_622))
                    (all_step (c := 0) _
                      (all_last _ part24_366)
                      (all_last _ part24_878)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_238)
                      (all_last _ part24_750))
                    (all_step (c := 0) _
                      (all_last _ part24_494)
                      (all_last _ part24_1006))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_30)
                      (all_last _ part24_542))
                    (all_step (c := 0) _
                      (all_last _ part24_286)
                      (all_last _ part24_798)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_158)
                      (all_last _ part24_670))
                    (all_step (c := 0) _
                      (all_last _ part24_414)
                      (all_last _ part24_926))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_94)
                      (all_last _ part24_606))
                    (all_step (c := 0) _
                      (all_last _ part24_350)
                      (all_last _ part24_862)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_222)
                      (all_last _ part24_734))
                    (all_step (c := 0) _
                      (all_last _ part24_478)
                      (all_last _ part24_990)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_62)
                      (all_last _ part24_574))
                    (all_step (c := 0) _
                      (all_last _ part24_318)
                      (all_last _ part24_830)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_190)
                      (all_last _ part24_702))
                    (all_step (c := 0) _
                      (all_last _ part24_446)
                      (all_last _ part24_958))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_126)
                      (all_last _ part24_638))
                    (all_step (c := 0) _
                      (all_last _ part24_382)
                      (all_last _ part24_894)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_254)
                      (all_last _ part24_766))
                    (all_step (c := 0) _
                      (all_last _ part24_510)
                      (all_last _ part24_1022))))))))))
    (all_step (c := 8) _
      (all_step (c := 7) _
        (all_step (c := 6) _
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_1)
                      (all_last _ part24_513))
                    (all_step (c := 0) _
                      (all_last _ part24_257)
                      (all_last _ part24_769)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_129)
                      (all_last _ part24_641))
                    (all_step (c := 0) _
                      (all_last _ part24_385)
                      (all_last _ part24_897))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_65)
                      (all_last _ part24_577))
                    (all_step (c := 0) _
                      (all_last _ part24_321)
                      (all_last _ part24_833)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_193)
                      (all_last _ part24_705))
                    (all_step (c := 0) _
                      (all_last _ part24_449)
                      (all_last _ part24_961)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_33)
                      (all_last _ part24_545))
                    (all_step (c := 0) _
                      (all_last _ part24_289)
                      (all_last _ part24_801)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_161)
                      (all_last _ part24_673))
                    (all_step (c := 0) _
                      (all_last _ part24_417)
                      (all_last _ part24_929))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_97)
                      (all_last _ part24_609))
                    (all_step (c := 0) _
                      (all_last _ part24_353)
                      (all_last _ part24_865)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_225)
                      (all_last _ part24_737))
                    (all_step (c := 0) _
                      (all_last _ part24_481)
                      (all_last _ part24_993))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_17)
                      (all_last _ part24_529))
                    (all_step (c := 0) _
                      (all_last _ part24_273)
                      (all_last _ part24_785)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_145)
                      (all_last _ part24_657))
                    (all_step (c := 0) _
                      (all_last _ part24_401)
                      (all_last _ part24_913))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_81)
                      (all_last _ part24_593))
                    (all_step (c := 0) _
                      (all_last _ part24_337)
                      (all_last _ part24_849)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_209)
                      (all_last _ part24_721))
                    (all_step (c := 0) _
                      (all_last _ part24_465)
                      (all_last _ part24_977)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_49)
                      (all_last _ part24_561))
                    (all_step (c := 0) _
                      (all_last _ part24_305)
                      (all_last _ part24_817)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_177)
                      (all_last _ part24_689))
                    (all_step (c := 0) _
                      (all_last _ part24_433)
                      (all_last _ part24_945))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_113)
                      (all_last _ part24_625))
                    (all_step (c := 0) _
                      (all_last _ part24_369)
                      (all_last _ part24_881)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_241)
                      (all_last _ part24_753))
                    (all_step (c := 0) _
                      (all_last _ part24_497)
                      (all_last _ part24_1009)))))))
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_9)
                      (all_last _ part24_521))
                    (all_step (c := 0) _
                      (all_last _ part24_265)
                      (all_last _ part24_777)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_137)
                      (all_last _ part24_649))
                    (all_step (c := 0) _
                      (all_last _ part24_393)
                      (all_last _ part24_905))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_73)
                      (all_last _ part24_585))
                    (all_step (c := 0) _
                      (all_last _ part24_329)
                      (all_last _ part24_841)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_201)
                      (all_last _ part24_713))
                    (all_step (c := 0) _
                      (all_last _ part24_457)
                      (all_last _ part24_969)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_41)
                      (all_last _ part24_553))
                    (all_step (c := 0) _
                      (all_last _ part24_297)
                      (all_last _ part24_809)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_169)
                      (all_last _ part24_681))
                    (all_step (c := 0) _
                      (all_last _ part24_425)
                      (all_last _ part24_937))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_105)
                      (all_last _ part24_617))
                    (all_step (c := 0) _
                      (all_last _ part24_361)
                      (all_last _ part24_873)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_233)
                      (all_last _ part24_745))
                    (all_step (c := 0) _
                      (all_last _ part24_489)
                      (all_last _ part24_1001))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_25)
                      (all_last _ part24_537))
                    (all_step (c := 0) _
                      (all_last _ part24_281)
                      (all_last _ part24_793)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_153)
                      (all_last _ part24_665))
                    (all_step (c := 0) _
                      (all_last _ part24_409)
                      (all_last _ part24_921))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_89)
                      (all_last _ part24_601))
                    (all_step (c := 0) _
                      (all_last _ part24_345)
                      (all_last _ part24_857)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_217)
                      (all_last _ part24_729))
                    (all_step (c := 0) _
                      (all_last _ part24_473)
                      (all_last _ part24_985)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_57)
                      (all_last _ part24_569))
                    (all_step (c := 0) _
                      (all_last _ part24_313)
                      (all_last _ part24_825)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_185)
                      (all_last _ part24_697))
                    (all_step (c := 0) _
                      (all_last _ part24_441)
                      (all_last _ part24_953))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_121)
                      (all_last _ part24_633))
                    (all_step (c := 0) _
                      (all_last _ part24_377)
                      (all_last _ part24_889)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_249)
                      (all_last _ part24_761))
                    (all_step (c := 0) _
                      (all_last _ part24_505)
                      (all_last _ part24_1017))))))))
        (all_step (c := 6) _
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_5)
                      (all_last _ part24_517))
                    (all_step (c := 0) _
                      (all_last _ part24_261)
                      (all_last _ part24_773)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_133)
                      (all_last _ part24_645))
                    (all_step (c := 0) _
                      (all_last _ part24_389)
                      (all_last _ part24_901))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_69)
                      (all_last _ part24_581))
                    (all_step (c := 0) _
                      (all_last _ part24_325)
                      (all_last _ part24_837)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_197)
                      (all_last _ part24_709))
                    (all_step (c := 0) _
                      (all_last _ part24_453)
                      (all_last _ part24_965)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_37)
                      (all_last _ part24_549))
                    (all_step (c := 0) _
                      (all_last _ part24_293)
                      (all_last _ part24_805)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_165)
                      (all_last _ part24_677))
                    (all_step (c := 0) _
                      (all_last _ part24_421)
                      (all_last _ part24_933))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_101)
                      (all_last _ part24_613))
                    (all_step (c := 0) _
                      (all_last _ part24_357)
                      (all_last _ part24_869)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_229)
                      (all_last _ part24_741))
                    (all_step (c := 0) _
                      (all_last _ part24_485)
                      (all_last _ part24_997))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_21)
                      (all_last _ part24_533))
                    (all_step (c := 0) _
                      (all_last _ part24_277)
                      (all_last _ part24_789)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_149)
                      (all_last _ part24_661))
                    (all_step (c := 0) _
                      (all_last _ part24_405)
                      (all_last _ part24_917))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_85)
                      (all_last _ part24_597))
                    (all_step (c := 0) _
                      (all_last _ part24_341)
                      (all_last _ part24_853)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_213)
                      (all_last _ part24_725))
                    (all_step (c := 0) _
                      (all_last _ part24_469)
                      (all_last _ part24_981)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_53)
                      (all_last _ part24_565))
                    (all_step (c := 0) _
                      (all_last _ part24_309)
                      (all_last _ part24_821)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_181)
                      (all_last _ part24_693))
                    (all_step (c := 0) _
                      (all_last _ part24_437)
                      (all_last _ part24_949))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_117)
                      (all_last _ part24_629))
                    (all_step (c := 0) _
                      (all_last _ part24_373)
                      (all_last _ part24_885)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_245)
                      (all_last _ part24_757))
                    (all_step (c := 0) _
                      (all_last _ part24_501)
                      (all_last _ part24_1013)))))))
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_13)
                      (all_last _ part24_525))
                    (all_step (c := 0) _
                      (all_last _ part24_269)
                      (all_last _ part24_781)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_141)
                      (all_last _ part24_653))
                    (all_step (c := 0) _
                      (all_last _ part24_397)
                      (all_last _ part24_909))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_77)
                      (all_last _ part24_589))
                    (all_step (c := 0) _
                      (all_last _ part24_333)
                      (all_last _ part24_845)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_205)
                      (all_last _ part24_717))
                    (all_step (c := 0) _
                      (all_last _ part24_461)
                      (all_last _ part24_973)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_45)
                      (all_last _ part24_557))
                    (all_step (c := 0) _
                      (all_last _ part24_301)
                      (all_last _ part24_813)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_173)
                      (all_last _ part24_685))
                    (all_step (c := 0) _
                      (all_last _ part24_429)
                      (all_last _ part24_941))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_109)
                      (all_last _ part24_621))
                    (all_step (c := 0) _
                      (all_last _ part24_365)
                      (all_last _ part24_877)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_237)
                      (all_last _ part24_749))
                    (all_step (c := 0) _
                      (all_last _ part24_493)
                      (all_last _ part24_1005))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_29)
                      (all_last _ part24_541))
                    (all_step (c := 0) _
                      (all_last _ part24_285)
                      (all_last _ part24_797)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_157)
                      (all_last _ part24_669))
                    (all_step (c := 0) _
                      (all_last _ part24_413)
                      (all_last _ part24_925))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_93)
                      (all_last _ part24_605))
                    (all_step (c := 0) _
                      (all_last _ part24_349)
                      (all_last _ part24_861)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_221)
                      (all_last _ part24_733))
                    (all_step (c := 0) _
                      (all_last _ part24_477)
                      (all_last _ part24_989)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_61)
                      (all_last _ part24_573))
                    (all_step (c := 0) _
                      (all_last _ part24_317)
                      (all_last _ part24_829)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_189)
                      (all_last _ part24_701))
                    (all_step (c := 0) _
                      (all_last _ part24_445)
                      (all_last _ part24_957))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_125)
                      (all_last _ part24_637))
                    (all_step (c := 0) _
                      (all_last _ part24_381)
                      (all_last _ part24_893)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_253)
                      (all_last _ part24_765))
                    (all_step (c := 0) _
                      (all_last _ part24_509)
                      (all_last _ part24_1021)))))))))
      (all_step (c := 7) _
        (all_step (c := 6) _
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_3)
                      (all_last _ part24_515))
                    (all_step (c := 0) _
                      (all_last _ part24_259)
                      (all_last _ part24_771)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_131)
                      (all_last _ part24_643))
                    (all_step (c := 0) _
                      (all_last _ part24_387)
                      (all_last _ part24_899))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_67)
                      (all_last _ part24_579))
                    (all_step (c := 0) _
                      (all_last _ part24_323)
                      (all_last _ part24_835)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_195)
                      (all_last _ part24_707))
                    (all_step (c := 0) _
                      (all_last _ part24_451)
                      (all_last _ part24_963)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_35)
                      (all_last _ part24_547))
                    (all_step (c := 0) _
                      (all_last _ part24_291)
                      (all_last _ part24_803)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_163)
                      (all_last _ part24_675))
                    (all_step (c := 0) _
                      (all_last _ part24_419)
                      (all_last _ part24_931))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_99)
                      (all_last _ part24_611))
                    (all_step (c := 0) _
                      (all_last _ part24_355)
                      (all_last _ part24_867)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_227)
                      (all_last _ part24_739))
                    (all_step (c := 0) _
                      (all_last _ part24_483)
                      (all_last _ part24_995))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_19)
                      (all_last _ part24_531))
                    (all_step (c := 0) _
                      (all_last _ part24_275)
                      (all_last _ part24_787)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_147)
                      (all_last _ part24_659))
                    (all_step (c := 0) _
                      (all_last _ part24_403)
                      (all_last _ part24_915))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_83)
                      (all_last _ part24_595))
                    (all_step (c := 0) _
                      (all_last _ part24_339)
                      (all_last _ part24_851)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_211)
                      (all_last _ part24_723))
                    (all_step (c := 0) _
                      (all_last _ part24_467)
                      (all_last _ part24_979)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_51)
                      (all_last _ part24_563))
                    (all_step (c := 0) _
                      (all_last _ part24_307)
                      (all_last _ part24_819)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_179)
                      (all_last _ part24_691))
                    (all_step (c := 0) _
                      (all_last _ part24_435)
                      (all_last _ part24_947))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_115)
                      (all_last _ part24_627))
                    (all_step (c := 0) _
                      (all_last _ part24_371)
                      (all_last _ part24_883)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_243)
                      (all_last _ part24_755))
                    (all_step (c := 0) _
                      (all_last _ part24_499)
                      (all_last _ part24_1011)))))))
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_11)
                      (all_last _ part24_523))
                    (all_step (c := 0) _
                      (all_last _ part24_267)
                      (all_last _ part24_779)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_139)
                      (all_last _ part24_651))
                    (all_step (c := 0) _
                      (all_last _ part24_395)
                      (all_last _ part24_907))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_75)
                      (all_last _ part24_587))
                    (all_step (c := 0) _
                      (all_last _ part24_331)
                      (all_last _ part24_843)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_203)
                      (all_last _ part24_715))
                    (all_step (c := 0) _
                      (all_last _ part24_459)
                      (all_last _ part24_971)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_43)
                      (all_last _ part24_555))
                    (all_step (c := 0) _
                      (all_last _ part24_299)
                      (all_last _ part24_811)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_171)
                      (all_last _ part24_683))
                    (all_step (c := 0) _
                      (all_last _ part24_427)
                      (all_last _ part24_939))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_107)
                      (all_last _ part24_619))
                    (all_step (c := 0) _
                      (all_last _ part24_363)
                      (all_last _ part24_875)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_235)
                      (all_last _ part24_747))
                    (all_step (c := 0) _
                      (all_last _ part24_491)
                      (all_last _ part24_1003))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_27)
                      (all_last _ part24_539))
                    (all_step (c := 0) _
                      (all_last _ part24_283)
                      (all_last _ part24_795)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_155)
                      (all_last _ part24_667))
                    (all_step (c := 0) _
                      (all_last _ part24_411)
                      (all_last _ part24_923))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_91)
                      (all_last _ part24_603))
                    (all_step (c := 0) _
                      (all_last _ part24_347)
                      (all_last _ part24_859)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_219)
                      (all_last _ part24_731))
                    (all_step (c := 0) _
                      (all_last _ part24_475)
                      (all_last _ part24_987)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_59)
                      (all_last _ part24_571))
                    (all_step (c := 0) _
                      (all_last _ part24_315)
                      (all_last _ part24_827)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_187)
                      (all_last _ part24_699))
                    (all_step (c := 0) _
                      (all_last _ part24_443)
                      (all_last _ part24_955))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_123)
                      (all_last _ part24_635))
                    (all_step (c := 0) _
                      (all_last _ part24_379)
                      (all_last _ part24_891)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_251)
                      (all_last _ part24_763))
                    (all_step (c := 0) _
                      (all_last _ part24_507)
                      (all_last _ part24_1019))))))))
        (all_step (c := 6) _
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_7)
                      (all_last _ part24_519))
                    (all_step (c := 0) _
                      (all_last _ part24_263)
                      (all_last _ part24_775)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_135)
                      (all_last _ part24_647))
                    (all_step (c := 0) _
                      (all_last _ part24_391)
                      (all_last _ part24_903))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_71)
                      (all_last _ part24_583))
                    (all_step (c := 0) _
                      (all_last _ part24_327)
                      (all_last _ part24_839)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_199)
                      (all_last _ part24_711))
                    (all_step (c := 0) _
                      (all_last _ part24_455)
                      (all_last _ part24_967)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_39)
                      (all_last _ part24_551))
                    (all_step (c := 0) _
                      (all_last _ part24_295)
                      (all_last _ part24_807)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_167)
                      (all_last _ part24_679))
                    (all_step (c := 0) _
                      (all_last _ part24_423)
                      (all_last _ part24_935))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_103)
                      (all_last _ part24_615))
                    (all_step (c := 0) _
                      (all_last _ part24_359)
                      (all_last _ part24_871)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_231)
                      (all_last _ part24_743))
                    (all_step (c := 0) _
                      (all_last _ part24_487)
                      (all_last _ part24_999))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_23)
                      (all_last _ part24_535))
                    (all_step (c := 0) _
                      (all_last _ part24_279)
                      (all_last _ part24_791)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_151)
                      (all_last _ part24_663))
                    (all_step (c := 0) _
                      (all_last _ part24_407)
                      (all_last _ part24_919))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_87)
                      (all_last _ part24_599))
                    (all_step (c := 0) _
                      (all_last _ part24_343)
                      (all_last _ part24_855)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_215)
                      (all_last _ part24_727))
                    (all_step (c := 0) _
                      (all_last _ part24_471)
                      (all_last _ part24_983)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_55)
                      (all_last _ part24_567))
                    (all_step (c := 0) _
                      (all_last _ part24_311)
                      (all_last _ part24_823)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_183)
                      (all_last _ part24_695))
                    (all_step (c := 0) _
                      (all_last _ part24_439)
                      (all_last _ part24_951))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_119)
                      (all_last _ part24_631))
                    (all_step (c := 0) _
                      (all_last _ part24_375)
                      (all_last _ part24_887)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_247)
                      (all_last _ part24_759))
                    (all_step (c := 0) _
                      (all_last _ part24_503)
                      (all_last _ part24_1015)))))))
          (all_step (c := 5) _
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_15)
                      (all_last _ part24_527))
                    (all_step (c := 0) _
                      (all_last _ part24_271)
                      (all_last _ part24_783)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_143)
                      (all_last _ part24_655))
                    (all_step (c := 0) _
                      (all_last _ part24_399)
                      (all_last _ part24_911))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_79)
                      (all_last _ part24_591))
                    (all_step (c := 0) _
                      (all_last _ part24_335)
                      (all_last _ part24_847)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_207)
                      (all_last _ part24_719))
                    (all_step (c := 0) _
                      (all_last _ part24_463)
                      (all_last _ part24_975)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_47)
                      (all_last _ part24_559))
                    (all_step (c := 0) _
                      (all_last _ part24_303)
                      (all_last _ part24_815)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_175)
                      (all_last _ part24_687))
                    (all_step (c := 0) _
                      (all_last _ part24_431)
                      (all_last _ part24_943))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_111)
                      (all_last _ part24_623))
                    (all_step (c := 0) _
                      (all_last _ part24_367)
                      (all_last _ part24_879)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_239)
                      (all_last _ part24_751))
                    (all_step (c := 0) _
                      (all_last _ part24_495)
                      (all_last _ part24_1007))))))
            (all_step (c := 4) _
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_31)
                      (all_last _ part24_543))
                    (all_step (c := 0) _
                      (all_last _ part24_287)
                      (all_last _ part24_799)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_159)
                      (all_last _ part24_671))
                    (all_step (c := 0) _
                      (all_last _ part24_415)
                      (all_last _ part24_927))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_95)
                      (all_last _ part24_607))
                    (all_step (c := 0) _
                      (all_last _ part24_351)
                      (all_last _ part24_863)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_223)
                      (all_last _ part24_735))
                    (all_step (c := 0) _
                      (all_last _ part24_479)
                      (all_last _ part24_991)))))
              (all_step (c := 3) _
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_63)
                      (all_last _ part24_575))
                    (all_step (c := 0) _
                      (all_last _ part24_319)
                      (all_last _ part24_831)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_191)
                      (all_last _ part24_703))
                    (all_step (c := 0) _
                      (all_last _ part24_447)
                      (all_last _ part24_959))))
                (all_step (c := 2) _
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_127)
                      (all_last _ part24_639))
                    (all_step (c := 0) _
                      (all_last _ part24_383)
                      (all_last _ part24_895)))
                  (all_step (c := 1) _
                    (all_step (c := 0) _
                      (all_last _ part24_255)
                      (all_last _ part24_767))
                    (all_step (c := 0) _
                      (all_last _ part24_511)
                      (all_last _ part24_1023)))))))))))

theorem groupRoot24 : Enclosed 24 19730767066518441448944702418 131072 :=
  of_blocks (k := 14) (c := 10) (V := grid24.Y) (R := grid24.J) scalar24 blocks24

end
end Theory.KitaevCut.CutBits
