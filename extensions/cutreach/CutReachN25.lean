import CutBlocksData

/-!
# A simple positive root for the cut with 25 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.CutBits
noncomputable section

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  putInputs (source.parent.getD ".") 14 11
    19523121687502535549260316519 262144 20000000000000000000000000000 `Theory.KitaevCut.CutBits.grid25

theorem scalar25 : scalarTest 14 11 19523121687502535549260316519 262144 20000000000000000000000000000
    grid25.X grid25.Z = true := by decide +kernel

noncomputable def run25 : Cube 11 → Bool :=
  blockTest 14 11 19523121687502535549260316519 262144 20000000000000000000000000000
    grid25.X grid25.Y grid25.Z grid25.J

theorem part25_0 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_2 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_3 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_4 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_5 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_6 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_7 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_8 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_9 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_10 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_11 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_12 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_13 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_14 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_15 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_16 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_17 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_18 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_19 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_20 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_21 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_22 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_23 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_24 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_25 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_26 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_27 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_28 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_29 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_30 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_31 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_32 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_33 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_34 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_35 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_36 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_37 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_38 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_39 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_40 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_41 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_42 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_43 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_44 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_45 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_46 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_47 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_48 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_49 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_50 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_51 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_52 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_53 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_54 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_55 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_56 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_57 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_58 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_59 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_60 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_61 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_62 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_63 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_64 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_65 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_66 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_67 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_68 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_69 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_70 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_71 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_72 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_73 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_74 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_75 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_76 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_77 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_78 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_79 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_80 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_81 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_82 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_83 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_84 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_85 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_86 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_87 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_88 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_89 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_90 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_91 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_92 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_93 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_94 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_95 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_96 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_97 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_98 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_99 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_100 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_101 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_102 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_103 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_104 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_105 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_106 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_107 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_108 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_109 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_110 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_111 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_112 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_113 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_114 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_115 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_116 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_117 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_118 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_119 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_120 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_121 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_122 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_123 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_124 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_125 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_126 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_127 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_128 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_129 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_130 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_131 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_132 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_133 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_134 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_135 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_136 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_137 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_138 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_139 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_140 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_141 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_142 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_143 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_144 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_145 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_146 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_147 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_148 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_149 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_150 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_151 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_152 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_153 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_154 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_155 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_156 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_157 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_158 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_159 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_160 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_161 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_162 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_163 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_164 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_165 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_166 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_167 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_168 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_169 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_170 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_171 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_172 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_173 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_174 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_175 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_176 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_177 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_178 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_179 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_180 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_181 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_182 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_183 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_184 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_185 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_186 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_187 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_188 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_189 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_190 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_191 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_192 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_193 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_194 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_195 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_196 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_197 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_198 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_199 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_200 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_201 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_202 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_203 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_204 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_205 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_206 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_207 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_208 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_209 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_210 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_211 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_212 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_213 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_214 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_215 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_216 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_217 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_218 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_219 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_220 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_221 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_222 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_223 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_224 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_225 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_226 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_227 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_228 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_229 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_230 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_231 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_232 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_233 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_234 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_235 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_236 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_237 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_238 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_239 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_240 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_241 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_242 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_243 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_244 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_245 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_246 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_247 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_248 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_249 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_250 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_251 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_252 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_253 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_254 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_255 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_256 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_257 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_258 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_259 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_260 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_261 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_262 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_263 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_264 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_265 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_266 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_267 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_268 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_269 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_270 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_271 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_272 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_273 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_274 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_275 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_276 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_277 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_278 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_279 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_280 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_281 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_282 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_283 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_284 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_285 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_286 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_287 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_288 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_289 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_290 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_291 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_292 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_293 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_294 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_295 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_296 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_297 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_298 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_299 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_300 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_301 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_302 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_303 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_304 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_305 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_306 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_307 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_308 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_309 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_310 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_311 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_312 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_313 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_314 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_315 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_316 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_317 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_318 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_319 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_320 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_321 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_322 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_323 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_324 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_325 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_326 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_327 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_328 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_329 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_330 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_331 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_332 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_333 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_334 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_335 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_336 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_337 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_338 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_339 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_340 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_341 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_342 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_343 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_344 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_345 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_346 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_347 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_348 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_349 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_350 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_351 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_352 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_353 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_354 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_355 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_356 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_357 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_358 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_359 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_360 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_361 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_362 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_363 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_364 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_365 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_366 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_367 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_368 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_369 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_370 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_371 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_372 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_373 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_374 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_375 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_376 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_377 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_378 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_379 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_380 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_381 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_382 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_383 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_384 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_385 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_386 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_387 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_388 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_389 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_390 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_391 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_392 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_393 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_394 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_395 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_396 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_397 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_398 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_399 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_400 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_401 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_402 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_403 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_404 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_405 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_406 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_407 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_408 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_409 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_410 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_411 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_412 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_413 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_414 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_415 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_416 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_417 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_418 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_419 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_420 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_421 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_422 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_423 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_424 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_425 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_426 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_427 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_428 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_429 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_430 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_431 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_432 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_433 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_434 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_435 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_436 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_437 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_438 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_439 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_440 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_441 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_442 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_443 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_444 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_445 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_446 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_447 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_448 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_449 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_450 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_451 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_452 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_453 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_454 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_455 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_456 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_457 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_458 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_459 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_460 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_461 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_462 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_463 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_464 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_465 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_466 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_467 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_468 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_469 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_470 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_471 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_472 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_473 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_474 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_475 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_476 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_477 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_478 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_479 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_480 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_481 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_482 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_483 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_484 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_485 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_486 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_487 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_488 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_489 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_490 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_491 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_492 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_493 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_494 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_495 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_496 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_497 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_498 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_499 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_500 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_501 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_502 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_503 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_504 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_505 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_506 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_507 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_508 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_509 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_510 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_511 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_512 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_513 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_514 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_515 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_516 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_517 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_518 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_519 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_520 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_521 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_522 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_523 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_524 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_525 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_526 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_527 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_528 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_529 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_530 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_531 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_532 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_533 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_534 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_535 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_536 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_537 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_538 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_539 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_540 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_541 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_542 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_543 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_544 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_545 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_546 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_547 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_548 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_549 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_550 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_551 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_552 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_553 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_554 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_555 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_556 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_557 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_558 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_559 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_560 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_561 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_562 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_563 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_564 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_565 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_566 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_567 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_568 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_569 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_570 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_571 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_572 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_573 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_574 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_575 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_576 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_577 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_578 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_579 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_580 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_581 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_582 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_583 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_584 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_585 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_586 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_587 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_588 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_589 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_590 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_591 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_592 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_593 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_594 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_595 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_596 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_597 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_598 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_599 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_600 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_601 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_602 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_603 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_604 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_605 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_606 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_607 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_608 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_609 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_610 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_611 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_612 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_613 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_614 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_615 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_616 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_617 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_618 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_619 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_620 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_621 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_622 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_623 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_624 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_625 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_626 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_627 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_628 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_629 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_630 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_631 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_632 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_633 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_634 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_635 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_636 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_637 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_638 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_639 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_640 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_641 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_642 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_643 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_644 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_645 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_646 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_647 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_648 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_649 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_650 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_651 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_652 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_653 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_654 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_655 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_656 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_657 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_658 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_659 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_660 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_661 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_662 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_663 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_664 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_665 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_666 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_667 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_668 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_669 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_670 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_671 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_672 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_673 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_674 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_675 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_676 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_677 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_678 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_679 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_680 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_681 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_682 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_683 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_684 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_685 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_686 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_687 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_688 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_689 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_690 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_691 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_692 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_693 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_694 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_695 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_696 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_697 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_698 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_699 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_700 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_701 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_702 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_703 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_704 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_705 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_706 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_707 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_708 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_709 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_710 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_711 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_712 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_713 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_714 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_715 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_716 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_717 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_718 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_719 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_720 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_721 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_722 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_723 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_724 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_725 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_726 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_727 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_728 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_729 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_730 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_731 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_732 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_733 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_734 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_735 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_736 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_737 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_738 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_739 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_740 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_741 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_742 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_743 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_744 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_745 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_746 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_747 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_748 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_749 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_750 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_751 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_752 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_753 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_754 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_755 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_756 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_757 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_758 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_759 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_760 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_761 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_762 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_763 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_764 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_765 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_766 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_767 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_768 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_769 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_770 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_771 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_772 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_773 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_774 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_775 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_776 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_777 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_778 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_779 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_780 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_781 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_782 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_783 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_784 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_785 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_786 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_787 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_788 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_789 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_790 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_791 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_792 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_793 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_794 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_795 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_796 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_797 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_798 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_799 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_800 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_801 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_802 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_803 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_804 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_805 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_806 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_807 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_808 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_809 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_810 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_811 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_812 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_813 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_814 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_815 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_816 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_817 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_818 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_819 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_820 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_821 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_822 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_823 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_824 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_825 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_826 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_827 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_828 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_829 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_830 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_831 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_832 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_833 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_834 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_835 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_836 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_837 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_838 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_839 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_840 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_841 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_842 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_843 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_844 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_845 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_846 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_847 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_848 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_849 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_850 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_851 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_852 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_853 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_854 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_855 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_856 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_857 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_858 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_859 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_860 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_861 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_862 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_863 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_864 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_865 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_866 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_867 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_868 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_869 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_870 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_871 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_872 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_873 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_874 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_875 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_876 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_877 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_878 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_879 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_880 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_881 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_882 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_883 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_884 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_885 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_886 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_887 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_888 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_889 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_890 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_891 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_892 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_893 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_894 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_895 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_896 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_897 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_898 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_899 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_900 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_901 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_902 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_903 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_904 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_905 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_906 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_907 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_908 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_909 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_910 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_911 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_912 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_913 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_914 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_915 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_916 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_917 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_918 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_919 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_920 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_921 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_922 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_923 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_924 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_925 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_926 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_927 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_928 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_929 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_930 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_931 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_932 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_933 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_934 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_935 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_936 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_937 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_938 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_939 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_940 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_941 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_942 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_943 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_944 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_945 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_946 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_947 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_948 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_949 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_950 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_951 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_952 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_953 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_954 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_955 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_956 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_957 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_958 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_959 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_960 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_961 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_962 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_963 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_964 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_965 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_966 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_967 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_968 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_969 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_970 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_971 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_972 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_973 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_974 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_975 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_976 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_977 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_978 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_979 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_980 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_981 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_982 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_983 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_984 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_985 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_986 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_987 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_988 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_989 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_990 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_991 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_992 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_993 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_994 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_995 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_996 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_997 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_998 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_999 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1000 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1001 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1002 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1003 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1004 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1005 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1006 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1007 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1008 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1009 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1010 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1011 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1012 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1013 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1014 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1015 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1016 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1017 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1018 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1019 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1020 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1021 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1022 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1023 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))) = true := by
  decide +kernel

theorem part25_1024 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1025 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1026 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1027 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1028 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1029 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1030 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1031 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1032 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1033 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1034 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1035 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1036 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1037 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1038 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1039 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1040 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1041 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1042 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1043 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1044 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1045 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1046 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1047 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1048 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1049 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1050 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1051 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1052 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1053 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1054 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1055 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1056 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1057 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1058 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1059 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1060 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1061 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1062 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1063 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1064 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1065 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1066 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1067 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1068 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1069 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1070 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1071 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1072 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1073 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1074 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1075 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1076 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1077 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1078 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1079 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1080 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1081 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1082 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1083 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1084 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1085 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1086 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1087 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1088 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1089 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1090 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1091 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1092 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1093 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1094 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1095 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1096 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1097 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1098 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1099 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1100 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1101 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1102 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1103 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1104 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1105 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1106 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1107 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1108 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1109 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1110 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1111 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1112 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1113 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1114 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1115 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1116 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1117 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1118 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1119 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1120 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1121 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1122 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1123 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1124 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1125 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1126 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1127 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1128 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1129 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1130 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1131 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1132 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1133 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1134 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1135 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1136 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1137 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1138 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1139 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1140 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1141 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1142 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1143 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1144 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1145 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1146 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1147 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1148 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1149 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1150 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1151 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1152 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1153 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1154 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1155 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1156 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1157 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1158 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1159 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1160 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1161 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1162 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1163 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1164 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1165 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1166 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1167 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1168 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1169 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1170 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1171 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1172 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1173 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1174 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1175 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1176 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1177 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1178 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1179 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1180 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1181 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1182 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1183 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1184 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1185 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1186 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1187 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1188 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1189 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1190 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1191 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1192 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1193 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1194 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1195 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1196 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1197 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1198 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1199 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1200 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1201 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1202 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1203 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1204 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1205 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1206 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1207 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1208 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1209 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1210 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1211 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1212 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1213 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1214 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1215 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1216 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1217 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1218 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1219 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1220 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1221 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1222 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1223 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1224 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1225 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1226 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1227 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1228 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1229 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1230 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1231 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1232 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1233 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1234 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1235 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1236 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1237 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1238 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1239 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1240 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1241 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1242 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1243 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1244 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1245 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1246 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1247 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1248 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1249 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1250 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1251 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1252 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1253 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1254 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1255 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1256 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1257 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1258 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1259 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1260 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1261 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1262 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1263 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1264 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1265 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1266 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1267 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1268 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1269 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1270 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1271 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1272 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1273 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1274 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1275 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1276 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1277 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1278 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1279 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1280 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1281 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1282 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1283 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1284 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1285 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1286 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1287 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1288 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1289 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1290 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1291 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1292 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1293 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1294 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1295 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1296 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1297 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1298 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1299 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1300 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1301 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1302 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1303 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1304 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1305 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1306 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1307 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1308 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1309 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1310 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1311 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1312 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1313 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1314 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1315 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1316 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1317 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1318 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1319 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1320 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1321 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1322 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1323 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1324 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1325 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1326 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1327 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1328 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1329 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1330 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1331 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1332 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1333 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1334 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1335 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1336 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1337 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1338 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1339 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1340 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1341 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1342 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1343 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1344 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1345 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1346 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1347 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1348 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1349 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1350 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1351 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1352 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1353 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1354 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1355 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1356 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1357 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1358 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1359 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1360 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1361 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1362 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1363 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1364 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1365 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1366 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1367 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1368 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1369 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1370 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1371 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1372 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1373 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1374 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1375 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1376 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1377 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1378 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1379 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1380 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1381 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1382 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1383 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1384 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1385 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1386 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1387 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1388 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1389 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1390 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1391 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1392 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1393 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1394 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1395 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1396 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1397 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1398 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1399 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1400 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1401 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1402 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1403 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1404 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1405 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1406 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1407 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1408 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1409 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1410 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1411 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1412 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1413 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1414 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1415 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1416 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1417 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1418 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1419 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1420 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1421 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1422 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1423 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1424 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1425 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1426 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1427 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1428 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1429 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1430 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1431 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1432 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1433 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1434 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1435 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1436 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1437 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1438 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1439 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1440 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1441 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1442 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1443 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1444 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1445 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1446 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1447 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1448 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1449 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1450 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1451 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1452 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1453 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1454 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1455 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1456 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1457 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1458 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1459 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1460 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1461 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1462 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1463 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1464 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1465 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1466 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1467 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1468 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1469 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1470 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1471 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1472 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1473 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1474 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1475 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1476 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1477 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1478 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1479 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1480 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1481 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1482 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1483 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1484 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1485 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1486 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1487 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1488 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1489 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1490 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1491 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1492 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1493 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1494 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1495 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1496 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1497 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1498 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1499 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1500 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1501 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1502 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1503 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1504 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1505 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1506 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1507 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1508 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1509 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1510 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1511 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1512 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1513 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1514 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1515 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1516 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1517 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1518 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1519 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1520 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1521 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1522 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1523 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1524 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1525 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1526 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1527 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1528 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1529 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1530 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1531 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1532 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1533 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1534 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1535 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1536 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1537 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1538 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1539 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1540 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1541 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1542 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1543 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1544 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1545 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1546 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1547 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1548 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1549 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1550 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1551 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1552 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1553 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1554 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1555 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1556 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1557 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1558 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1559 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1560 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1561 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1562 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1563 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1564 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1565 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1566 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1567 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1568 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1569 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1570 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1571 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1572 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1573 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1574 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1575 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1576 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1577 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1578 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1579 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1580 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1581 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1582 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1583 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1584 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1585 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1586 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1587 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1588 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1589 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1590 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1591 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1592 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1593 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1594 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1595 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1596 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1597 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1598 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1599 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1600 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1601 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1602 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1603 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1604 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1605 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1606 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1607 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1608 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1609 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1610 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1611 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1612 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1613 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1614 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1615 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1616 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1617 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1618 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1619 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1620 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1621 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1622 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1623 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1624 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1625 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1626 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1627 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1628 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1629 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1630 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1631 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1632 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1633 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1634 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1635 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1636 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1637 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1638 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1639 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1640 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1641 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1642 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1643 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1644 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1645 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1646 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1647 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1648 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1649 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1650 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1651 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1652 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1653 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1654 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1655 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1656 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1657 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1658 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1659 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1660 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1661 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1662 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1663 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1664 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1665 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1666 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1667 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1668 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1669 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1670 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1671 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1672 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1673 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1674 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1675 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1676 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1677 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1678 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1679 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1680 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1681 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1682 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1683 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1684 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1685 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1686 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1687 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1688 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1689 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1690 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1691 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1692 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1693 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1694 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1695 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1696 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1697 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1698 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1699 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1700 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1701 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1702 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1703 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1704 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1705 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1706 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1707 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1708 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1709 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1710 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1711 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1712 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1713 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1714 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1715 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1716 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1717 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1718 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1719 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1720 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1721 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1722 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1723 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1724 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1725 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1726 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1727 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1728 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1729 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1730 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1731 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1732 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1733 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1734 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1735 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1736 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1737 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1738 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1739 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1740 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1741 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1742 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1743 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1744 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1745 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1746 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1747 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1748 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1749 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1750 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1751 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1752 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1753 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1754 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1755 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1756 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1757 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1758 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1759 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1760 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1761 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1762 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1763 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1764 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1765 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1766 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1767 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1768 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1769 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1770 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1771 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1772 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1773 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1774 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1775 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1776 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1777 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1778 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1779 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1780 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1781 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1782 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1783 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1784 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1785 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1786 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1787 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1788 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1789 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1790 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1791 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1792 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1793 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1794 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1795 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1796 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1797 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1798 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1799 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1800 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1801 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1802 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1803 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1804 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1805 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1806 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1807 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1808 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1809 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1810 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1811 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1812 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1813 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1814 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1815 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1816 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1817 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1818 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1819 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1820 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1821 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1822 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1823 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1824 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1825 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1826 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1827 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1828 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1829 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1830 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1831 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1832 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1833 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1834 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1835 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1836 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1837 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1838 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1839 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1840 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1841 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1842 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1843 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1844 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1845 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1846 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1847 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1848 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1849 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1850 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1851 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1852 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1853 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1854 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1855 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1856 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1857 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1858 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1859 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1860 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1861 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1862 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1863 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1864 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1865 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1866 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1867 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1868 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1869 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1870 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1871 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1872 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1873 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1874 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1875 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1876 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1877 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1878 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1879 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1880 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1881 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1882 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1883 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1884 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1885 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1886 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1887 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1888 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1889 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1890 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1891 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1892 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1893 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1894 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1895 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1896 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1897 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1898 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1899 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1900 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1901 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1902 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1903 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1904 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1905 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1906 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1907 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1908 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1909 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1910 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1911 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1912 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1913 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1914 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1915 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1916 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1917 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1918 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1919 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1920 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1921 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1922 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1923 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1924 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1925 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1926 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1927 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1928 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1929 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1930 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1931 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1932 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1933 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1934 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1935 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1936 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1937 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1938 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1939 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1940 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1941 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1942 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1943 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1944 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1945 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1946 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1947 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1948 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1949 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1950 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1951 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1952 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1953 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1954 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1955 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1956 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1957 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1958 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1959 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1960 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1961 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1962 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1963 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1964 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1965 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1966 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1967 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1968 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1969 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1970 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1971 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1972 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1973 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1974 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1975 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1976 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1977 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1978 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1979 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1980 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1981 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1982 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1983 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1984 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1985 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1986 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1987 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1988 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1989 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1990 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1991 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1992 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1993 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1994 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1995 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1996 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1997 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1998 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_1999 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2000 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2001 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2002 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2003 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2004 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2005 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2006 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2007 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2008 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2009 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2010 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2011 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2012 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2013 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2014 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2015 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2016 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2017 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2018 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2019 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2020 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2021 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2022 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2023 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2024 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2025 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2026 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2027 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2028 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2029 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2030 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2031 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2032 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2033 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2034 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2035 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2036 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2037 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2038 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2039 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2040 : run25 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2041 : run25 (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2042 : run25 (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2043 : run25 (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2044 : run25 (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2045 : run25 (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2046 : run25 (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem part25_2047 : run25 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) = true := by
  decide +kernel

theorem blocks25 : ∀ i, run25 i = true :=
  (all_step (c := 10) _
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
                        (all_last _ part25_0)
                        (all_last _ part25_1024))
                      (all_step (c := 0) _
                        (all_last _ part25_512)
                        (all_last _ part25_1536)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_256)
                        (all_last _ part25_1280))
                      (all_step (c := 0) _
                        (all_last _ part25_768)
                        (all_last _ part25_1792))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_128)
                        (all_last _ part25_1152))
                      (all_step (c := 0) _
                        (all_last _ part25_640)
                        (all_last _ part25_1664)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_384)
                        (all_last _ part25_1408))
                      (all_step (c := 0) _
                        (all_last _ part25_896)
                        (all_last _ part25_1920)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_64)
                        (all_last _ part25_1088))
                      (all_step (c := 0) _
                        (all_last _ part25_576)
                        (all_last _ part25_1600)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_320)
                        (all_last _ part25_1344))
                      (all_step (c := 0) _
                        (all_last _ part25_832)
                        (all_last _ part25_1856))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_192)
                        (all_last _ part25_1216))
                      (all_step (c := 0) _
                        (all_last _ part25_704)
                        (all_last _ part25_1728)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_448)
                        (all_last _ part25_1472))
                      (all_step (c := 0) _
                        (all_last _ part25_960)
                        (all_last _ part25_1984))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_32)
                        (all_last _ part25_1056))
                      (all_step (c := 0) _
                        (all_last _ part25_544)
                        (all_last _ part25_1568)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_288)
                        (all_last _ part25_1312))
                      (all_step (c := 0) _
                        (all_last _ part25_800)
                        (all_last _ part25_1824))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_160)
                        (all_last _ part25_1184))
                      (all_step (c := 0) _
                        (all_last _ part25_672)
                        (all_last _ part25_1696)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_416)
                        (all_last _ part25_1440))
                      (all_step (c := 0) _
                        (all_last _ part25_928)
                        (all_last _ part25_1952)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_96)
                        (all_last _ part25_1120))
                      (all_step (c := 0) _
                        (all_last _ part25_608)
                        (all_last _ part25_1632)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_352)
                        (all_last _ part25_1376))
                      (all_step (c := 0) _
                        (all_last _ part25_864)
                        (all_last _ part25_1888))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_224)
                        (all_last _ part25_1248))
                      (all_step (c := 0) _
                        (all_last _ part25_736)
                        (all_last _ part25_1760)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_480)
                        (all_last _ part25_1504))
                      (all_step (c := 0) _
                        (all_last _ part25_992)
                        (all_last _ part25_2016)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_16)
                        (all_last _ part25_1040))
                      (all_step (c := 0) _
                        (all_last _ part25_528)
                        (all_last _ part25_1552)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_272)
                        (all_last _ part25_1296))
                      (all_step (c := 0) _
                        (all_last _ part25_784)
                        (all_last _ part25_1808))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_144)
                        (all_last _ part25_1168))
                      (all_step (c := 0) _
                        (all_last _ part25_656)
                        (all_last _ part25_1680)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_400)
                        (all_last _ part25_1424))
                      (all_step (c := 0) _
                        (all_last _ part25_912)
                        (all_last _ part25_1936)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_80)
                        (all_last _ part25_1104))
                      (all_step (c := 0) _
                        (all_last _ part25_592)
                        (all_last _ part25_1616)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_336)
                        (all_last _ part25_1360))
                      (all_step (c := 0) _
                        (all_last _ part25_848)
                        (all_last _ part25_1872))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_208)
                        (all_last _ part25_1232))
                      (all_step (c := 0) _
                        (all_last _ part25_720)
                        (all_last _ part25_1744)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_464)
                        (all_last _ part25_1488))
                      (all_step (c := 0) _
                        (all_last _ part25_976)
                        (all_last _ part25_2000))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_48)
                        (all_last _ part25_1072))
                      (all_step (c := 0) _
                        (all_last _ part25_560)
                        (all_last _ part25_1584)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_304)
                        (all_last _ part25_1328))
                      (all_step (c := 0) _
                        (all_last _ part25_816)
                        (all_last _ part25_1840))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_176)
                        (all_last _ part25_1200))
                      (all_step (c := 0) _
                        (all_last _ part25_688)
                        (all_last _ part25_1712)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_432)
                        (all_last _ part25_1456))
                      (all_step (c := 0) _
                        (all_last _ part25_944)
                        (all_last _ part25_1968)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_112)
                        (all_last _ part25_1136))
                      (all_step (c := 0) _
                        (all_last _ part25_624)
                        (all_last _ part25_1648)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_368)
                        (all_last _ part25_1392))
                      (all_step (c := 0) _
                        (all_last _ part25_880)
                        (all_last _ part25_1904))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_240)
                        (all_last _ part25_1264))
                      (all_step (c := 0) _
                        (all_last _ part25_752)
                        (all_last _ part25_1776)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_496)
                        (all_last _ part25_1520))
                      (all_step (c := 0) _
                        (all_last _ part25_1008)
                        (all_last _ part25_2032))))))))
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_8)
                        (all_last _ part25_1032))
                      (all_step (c := 0) _
                        (all_last _ part25_520)
                        (all_last _ part25_1544)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_264)
                        (all_last _ part25_1288))
                      (all_step (c := 0) _
                        (all_last _ part25_776)
                        (all_last _ part25_1800))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_136)
                        (all_last _ part25_1160))
                      (all_step (c := 0) _
                        (all_last _ part25_648)
                        (all_last _ part25_1672)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_392)
                        (all_last _ part25_1416))
                      (all_step (c := 0) _
                        (all_last _ part25_904)
                        (all_last _ part25_1928)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_72)
                        (all_last _ part25_1096))
                      (all_step (c := 0) _
                        (all_last _ part25_584)
                        (all_last _ part25_1608)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_328)
                        (all_last _ part25_1352))
                      (all_step (c := 0) _
                        (all_last _ part25_840)
                        (all_last _ part25_1864))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_200)
                        (all_last _ part25_1224))
                      (all_step (c := 0) _
                        (all_last _ part25_712)
                        (all_last _ part25_1736)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_456)
                        (all_last _ part25_1480))
                      (all_step (c := 0) _
                        (all_last _ part25_968)
                        (all_last _ part25_1992))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_40)
                        (all_last _ part25_1064))
                      (all_step (c := 0) _
                        (all_last _ part25_552)
                        (all_last _ part25_1576)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_296)
                        (all_last _ part25_1320))
                      (all_step (c := 0) _
                        (all_last _ part25_808)
                        (all_last _ part25_1832))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_168)
                        (all_last _ part25_1192))
                      (all_step (c := 0) _
                        (all_last _ part25_680)
                        (all_last _ part25_1704)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_424)
                        (all_last _ part25_1448))
                      (all_step (c := 0) _
                        (all_last _ part25_936)
                        (all_last _ part25_1960)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_104)
                        (all_last _ part25_1128))
                      (all_step (c := 0) _
                        (all_last _ part25_616)
                        (all_last _ part25_1640)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_360)
                        (all_last _ part25_1384))
                      (all_step (c := 0) _
                        (all_last _ part25_872)
                        (all_last _ part25_1896))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_232)
                        (all_last _ part25_1256))
                      (all_step (c := 0) _
                        (all_last _ part25_744)
                        (all_last _ part25_1768)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_488)
                        (all_last _ part25_1512))
                      (all_step (c := 0) _
                        (all_last _ part25_1000)
                        (all_last _ part25_2024)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_24)
                        (all_last _ part25_1048))
                      (all_step (c := 0) _
                        (all_last _ part25_536)
                        (all_last _ part25_1560)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_280)
                        (all_last _ part25_1304))
                      (all_step (c := 0) _
                        (all_last _ part25_792)
                        (all_last _ part25_1816))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_152)
                        (all_last _ part25_1176))
                      (all_step (c := 0) _
                        (all_last _ part25_664)
                        (all_last _ part25_1688)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_408)
                        (all_last _ part25_1432))
                      (all_step (c := 0) _
                        (all_last _ part25_920)
                        (all_last _ part25_1944)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_88)
                        (all_last _ part25_1112))
                      (all_step (c := 0) _
                        (all_last _ part25_600)
                        (all_last _ part25_1624)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_344)
                        (all_last _ part25_1368))
                      (all_step (c := 0) _
                        (all_last _ part25_856)
                        (all_last _ part25_1880))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_216)
                        (all_last _ part25_1240))
                      (all_step (c := 0) _
                        (all_last _ part25_728)
                        (all_last _ part25_1752)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_472)
                        (all_last _ part25_1496))
                      (all_step (c := 0) _
                        (all_last _ part25_984)
                        (all_last _ part25_2008))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_56)
                        (all_last _ part25_1080))
                      (all_step (c := 0) _
                        (all_last _ part25_568)
                        (all_last _ part25_1592)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_312)
                        (all_last _ part25_1336))
                      (all_step (c := 0) _
                        (all_last _ part25_824)
                        (all_last _ part25_1848))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_184)
                        (all_last _ part25_1208))
                      (all_step (c := 0) _
                        (all_last _ part25_696)
                        (all_last _ part25_1720)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_440)
                        (all_last _ part25_1464))
                      (all_step (c := 0) _
                        (all_last _ part25_952)
                        (all_last _ part25_1976)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_120)
                        (all_last _ part25_1144))
                      (all_step (c := 0) _
                        (all_last _ part25_632)
                        (all_last _ part25_1656)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_376)
                        (all_last _ part25_1400))
                      (all_step (c := 0) _
                        (all_last _ part25_888)
                        (all_last _ part25_1912))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_248)
                        (all_last _ part25_1272))
                      (all_step (c := 0) _
                        (all_last _ part25_760)
                        (all_last _ part25_1784)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_504)
                        (all_last _ part25_1528))
                      (all_step (c := 0) _
                        (all_last _ part25_1016)
                        (all_last _ part25_2040)))))))))
        (all_step (c := 7) _
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_4)
                        (all_last _ part25_1028))
                      (all_step (c := 0) _
                        (all_last _ part25_516)
                        (all_last _ part25_1540)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_260)
                        (all_last _ part25_1284))
                      (all_step (c := 0) _
                        (all_last _ part25_772)
                        (all_last _ part25_1796))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_132)
                        (all_last _ part25_1156))
                      (all_step (c := 0) _
                        (all_last _ part25_644)
                        (all_last _ part25_1668)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_388)
                        (all_last _ part25_1412))
                      (all_step (c := 0) _
                        (all_last _ part25_900)
                        (all_last _ part25_1924)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_68)
                        (all_last _ part25_1092))
                      (all_step (c := 0) _
                        (all_last _ part25_580)
                        (all_last _ part25_1604)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_324)
                        (all_last _ part25_1348))
                      (all_step (c := 0) _
                        (all_last _ part25_836)
                        (all_last _ part25_1860))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_196)
                        (all_last _ part25_1220))
                      (all_step (c := 0) _
                        (all_last _ part25_708)
                        (all_last _ part25_1732)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_452)
                        (all_last _ part25_1476))
                      (all_step (c := 0) _
                        (all_last _ part25_964)
                        (all_last _ part25_1988))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_36)
                        (all_last _ part25_1060))
                      (all_step (c := 0) _
                        (all_last _ part25_548)
                        (all_last _ part25_1572)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_292)
                        (all_last _ part25_1316))
                      (all_step (c := 0) _
                        (all_last _ part25_804)
                        (all_last _ part25_1828))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_164)
                        (all_last _ part25_1188))
                      (all_step (c := 0) _
                        (all_last _ part25_676)
                        (all_last _ part25_1700)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_420)
                        (all_last _ part25_1444))
                      (all_step (c := 0) _
                        (all_last _ part25_932)
                        (all_last _ part25_1956)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_100)
                        (all_last _ part25_1124))
                      (all_step (c := 0) _
                        (all_last _ part25_612)
                        (all_last _ part25_1636)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_356)
                        (all_last _ part25_1380))
                      (all_step (c := 0) _
                        (all_last _ part25_868)
                        (all_last _ part25_1892))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_228)
                        (all_last _ part25_1252))
                      (all_step (c := 0) _
                        (all_last _ part25_740)
                        (all_last _ part25_1764)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_484)
                        (all_last _ part25_1508))
                      (all_step (c := 0) _
                        (all_last _ part25_996)
                        (all_last _ part25_2020)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_20)
                        (all_last _ part25_1044))
                      (all_step (c := 0) _
                        (all_last _ part25_532)
                        (all_last _ part25_1556)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_276)
                        (all_last _ part25_1300))
                      (all_step (c := 0) _
                        (all_last _ part25_788)
                        (all_last _ part25_1812))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_148)
                        (all_last _ part25_1172))
                      (all_step (c := 0) _
                        (all_last _ part25_660)
                        (all_last _ part25_1684)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_404)
                        (all_last _ part25_1428))
                      (all_step (c := 0) _
                        (all_last _ part25_916)
                        (all_last _ part25_1940)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_84)
                        (all_last _ part25_1108))
                      (all_step (c := 0) _
                        (all_last _ part25_596)
                        (all_last _ part25_1620)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_340)
                        (all_last _ part25_1364))
                      (all_step (c := 0) _
                        (all_last _ part25_852)
                        (all_last _ part25_1876))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_212)
                        (all_last _ part25_1236))
                      (all_step (c := 0) _
                        (all_last _ part25_724)
                        (all_last _ part25_1748)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_468)
                        (all_last _ part25_1492))
                      (all_step (c := 0) _
                        (all_last _ part25_980)
                        (all_last _ part25_2004))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_52)
                        (all_last _ part25_1076))
                      (all_step (c := 0) _
                        (all_last _ part25_564)
                        (all_last _ part25_1588)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_308)
                        (all_last _ part25_1332))
                      (all_step (c := 0) _
                        (all_last _ part25_820)
                        (all_last _ part25_1844))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_180)
                        (all_last _ part25_1204))
                      (all_step (c := 0) _
                        (all_last _ part25_692)
                        (all_last _ part25_1716)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_436)
                        (all_last _ part25_1460))
                      (all_step (c := 0) _
                        (all_last _ part25_948)
                        (all_last _ part25_1972)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_116)
                        (all_last _ part25_1140))
                      (all_step (c := 0) _
                        (all_last _ part25_628)
                        (all_last _ part25_1652)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_372)
                        (all_last _ part25_1396))
                      (all_step (c := 0) _
                        (all_last _ part25_884)
                        (all_last _ part25_1908))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_244)
                        (all_last _ part25_1268))
                      (all_step (c := 0) _
                        (all_last _ part25_756)
                        (all_last _ part25_1780)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_500)
                        (all_last _ part25_1524))
                      (all_step (c := 0) _
                        (all_last _ part25_1012)
                        (all_last _ part25_2036))))))))
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_12)
                        (all_last _ part25_1036))
                      (all_step (c := 0) _
                        (all_last _ part25_524)
                        (all_last _ part25_1548)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_268)
                        (all_last _ part25_1292))
                      (all_step (c := 0) _
                        (all_last _ part25_780)
                        (all_last _ part25_1804))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_140)
                        (all_last _ part25_1164))
                      (all_step (c := 0) _
                        (all_last _ part25_652)
                        (all_last _ part25_1676)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_396)
                        (all_last _ part25_1420))
                      (all_step (c := 0) _
                        (all_last _ part25_908)
                        (all_last _ part25_1932)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_76)
                        (all_last _ part25_1100))
                      (all_step (c := 0) _
                        (all_last _ part25_588)
                        (all_last _ part25_1612)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_332)
                        (all_last _ part25_1356))
                      (all_step (c := 0) _
                        (all_last _ part25_844)
                        (all_last _ part25_1868))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_204)
                        (all_last _ part25_1228))
                      (all_step (c := 0) _
                        (all_last _ part25_716)
                        (all_last _ part25_1740)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_460)
                        (all_last _ part25_1484))
                      (all_step (c := 0) _
                        (all_last _ part25_972)
                        (all_last _ part25_1996))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_44)
                        (all_last _ part25_1068))
                      (all_step (c := 0) _
                        (all_last _ part25_556)
                        (all_last _ part25_1580)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_300)
                        (all_last _ part25_1324))
                      (all_step (c := 0) _
                        (all_last _ part25_812)
                        (all_last _ part25_1836))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_172)
                        (all_last _ part25_1196))
                      (all_step (c := 0) _
                        (all_last _ part25_684)
                        (all_last _ part25_1708)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_428)
                        (all_last _ part25_1452))
                      (all_step (c := 0) _
                        (all_last _ part25_940)
                        (all_last _ part25_1964)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_108)
                        (all_last _ part25_1132))
                      (all_step (c := 0) _
                        (all_last _ part25_620)
                        (all_last _ part25_1644)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_364)
                        (all_last _ part25_1388))
                      (all_step (c := 0) _
                        (all_last _ part25_876)
                        (all_last _ part25_1900))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_236)
                        (all_last _ part25_1260))
                      (all_step (c := 0) _
                        (all_last _ part25_748)
                        (all_last _ part25_1772)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_492)
                        (all_last _ part25_1516))
                      (all_step (c := 0) _
                        (all_last _ part25_1004)
                        (all_last _ part25_2028)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_28)
                        (all_last _ part25_1052))
                      (all_step (c := 0) _
                        (all_last _ part25_540)
                        (all_last _ part25_1564)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_284)
                        (all_last _ part25_1308))
                      (all_step (c := 0) _
                        (all_last _ part25_796)
                        (all_last _ part25_1820))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_156)
                        (all_last _ part25_1180))
                      (all_step (c := 0) _
                        (all_last _ part25_668)
                        (all_last _ part25_1692)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_412)
                        (all_last _ part25_1436))
                      (all_step (c := 0) _
                        (all_last _ part25_924)
                        (all_last _ part25_1948)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_92)
                        (all_last _ part25_1116))
                      (all_step (c := 0) _
                        (all_last _ part25_604)
                        (all_last _ part25_1628)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_348)
                        (all_last _ part25_1372))
                      (all_step (c := 0) _
                        (all_last _ part25_860)
                        (all_last _ part25_1884))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_220)
                        (all_last _ part25_1244))
                      (all_step (c := 0) _
                        (all_last _ part25_732)
                        (all_last _ part25_1756)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_476)
                        (all_last _ part25_1500))
                      (all_step (c := 0) _
                        (all_last _ part25_988)
                        (all_last _ part25_2012))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_60)
                        (all_last _ part25_1084))
                      (all_step (c := 0) _
                        (all_last _ part25_572)
                        (all_last _ part25_1596)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_316)
                        (all_last _ part25_1340))
                      (all_step (c := 0) _
                        (all_last _ part25_828)
                        (all_last _ part25_1852))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_188)
                        (all_last _ part25_1212))
                      (all_step (c := 0) _
                        (all_last _ part25_700)
                        (all_last _ part25_1724)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_444)
                        (all_last _ part25_1468))
                      (all_step (c := 0) _
                        (all_last _ part25_956)
                        (all_last _ part25_1980)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_124)
                        (all_last _ part25_1148))
                      (all_step (c := 0) _
                        (all_last _ part25_636)
                        (all_last _ part25_1660)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_380)
                        (all_last _ part25_1404))
                      (all_step (c := 0) _
                        (all_last _ part25_892)
                        (all_last _ part25_1916))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_252)
                        (all_last _ part25_1276))
                      (all_step (c := 0) _
                        (all_last _ part25_764)
                        (all_last _ part25_1788)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_508)
                        (all_last _ part25_1532))
                      (all_step (c := 0) _
                        (all_last _ part25_1020)
                        (all_last _ part25_2044))))))))))
      (all_step (c := 8) _
        (all_step (c := 7) _
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_2)
                        (all_last _ part25_1026))
                      (all_step (c := 0) _
                        (all_last _ part25_514)
                        (all_last _ part25_1538)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_258)
                        (all_last _ part25_1282))
                      (all_step (c := 0) _
                        (all_last _ part25_770)
                        (all_last _ part25_1794))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_130)
                        (all_last _ part25_1154))
                      (all_step (c := 0) _
                        (all_last _ part25_642)
                        (all_last _ part25_1666)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_386)
                        (all_last _ part25_1410))
                      (all_step (c := 0) _
                        (all_last _ part25_898)
                        (all_last _ part25_1922)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_66)
                        (all_last _ part25_1090))
                      (all_step (c := 0) _
                        (all_last _ part25_578)
                        (all_last _ part25_1602)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_322)
                        (all_last _ part25_1346))
                      (all_step (c := 0) _
                        (all_last _ part25_834)
                        (all_last _ part25_1858))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_194)
                        (all_last _ part25_1218))
                      (all_step (c := 0) _
                        (all_last _ part25_706)
                        (all_last _ part25_1730)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_450)
                        (all_last _ part25_1474))
                      (all_step (c := 0) _
                        (all_last _ part25_962)
                        (all_last _ part25_1986))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_34)
                        (all_last _ part25_1058))
                      (all_step (c := 0) _
                        (all_last _ part25_546)
                        (all_last _ part25_1570)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_290)
                        (all_last _ part25_1314))
                      (all_step (c := 0) _
                        (all_last _ part25_802)
                        (all_last _ part25_1826))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_162)
                        (all_last _ part25_1186))
                      (all_step (c := 0) _
                        (all_last _ part25_674)
                        (all_last _ part25_1698)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_418)
                        (all_last _ part25_1442))
                      (all_step (c := 0) _
                        (all_last _ part25_930)
                        (all_last _ part25_1954)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_98)
                        (all_last _ part25_1122))
                      (all_step (c := 0) _
                        (all_last _ part25_610)
                        (all_last _ part25_1634)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_354)
                        (all_last _ part25_1378))
                      (all_step (c := 0) _
                        (all_last _ part25_866)
                        (all_last _ part25_1890))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_226)
                        (all_last _ part25_1250))
                      (all_step (c := 0) _
                        (all_last _ part25_738)
                        (all_last _ part25_1762)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_482)
                        (all_last _ part25_1506))
                      (all_step (c := 0) _
                        (all_last _ part25_994)
                        (all_last _ part25_2018)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_18)
                        (all_last _ part25_1042))
                      (all_step (c := 0) _
                        (all_last _ part25_530)
                        (all_last _ part25_1554)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_274)
                        (all_last _ part25_1298))
                      (all_step (c := 0) _
                        (all_last _ part25_786)
                        (all_last _ part25_1810))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_146)
                        (all_last _ part25_1170))
                      (all_step (c := 0) _
                        (all_last _ part25_658)
                        (all_last _ part25_1682)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_402)
                        (all_last _ part25_1426))
                      (all_step (c := 0) _
                        (all_last _ part25_914)
                        (all_last _ part25_1938)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_82)
                        (all_last _ part25_1106))
                      (all_step (c := 0) _
                        (all_last _ part25_594)
                        (all_last _ part25_1618)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_338)
                        (all_last _ part25_1362))
                      (all_step (c := 0) _
                        (all_last _ part25_850)
                        (all_last _ part25_1874))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_210)
                        (all_last _ part25_1234))
                      (all_step (c := 0) _
                        (all_last _ part25_722)
                        (all_last _ part25_1746)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_466)
                        (all_last _ part25_1490))
                      (all_step (c := 0) _
                        (all_last _ part25_978)
                        (all_last _ part25_2002))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_50)
                        (all_last _ part25_1074))
                      (all_step (c := 0) _
                        (all_last _ part25_562)
                        (all_last _ part25_1586)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_306)
                        (all_last _ part25_1330))
                      (all_step (c := 0) _
                        (all_last _ part25_818)
                        (all_last _ part25_1842))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_178)
                        (all_last _ part25_1202))
                      (all_step (c := 0) _
                        (all_last _ part25_690)
                        (all_last _ part25_1714)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_434)
                        (all_last _ part25_1458))
                      (all_step (c := 0) _
                        (all_last _ part25_946)
                        (all_last _ part25_1970)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_114)
                        (all_last _ part25_1138))
                      (all_step (c := 0) _
                        (all_last _ part25_626)
                        (all_last _ part25_1650)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_370)
                        (all_last _ part25_1394))
                      (all_step (c := 0) _
                        (all_last _ part25_882)
                        (all_last _ part25_1906))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_242)
                        (all_last _ part25_1266))
                      (all_step (c := 0) _
                        (all_last _ part25_754)
                        (all_last _ part25_1778)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_498)
                        (all_last _ part25_1522))
                      (all_step (c := 0) _
                        (all_last _ part25_1010)
                        (all_last _ part25_2034))))))))
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_10)
                        (all_last _ part25_1034))
                      (all_step (c := 0) _
                        (all_last _ part25_522)
                        (all_last _ part25_1546)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_266)
                        (all_last _ part25_1290))
                      (all_step (c := 0) _
                        (all_last _ part25_778)
                        (all_last _ part25_1802))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_138)
                        (all_last _ part25_1162))
                      (all_step (c := 0) _
                        (all_last _ part25_650)
                        (all_last _ part25_1674)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_394)
                        (all_last _ part25_1418))
                      (all_step (c := 0) _
                        (all_last _ part25_906)
                        (all_last _ part25_1930)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_74)
                        (all_last _ part25_1098))
                      (all_step (c := 0) _
                        (all_last _ part25_586)
                        (all_last _ part25_1610)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_330)
                        (all_last _ part25_1354))
                      (all_step (c := 0) _
                        (all_last _ part25_842)
                        (all_last _ part25_1866))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_202)
                        (all_last _ part25_1226))
                      (all_step (c := 0) _
                        (all_last _ part25_714)
                        (all_last _ part25_1738)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_458)
                        (all_last _ part25_1482))
                      (all_step (c := 0) _
                        (all_last _ part25_970)
                        (all_last _ part25_1994))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_42)
                        (all_last _ part25_1066))
                      (all_step (c := 0) _
                        (all_last _ part25_554)
                        (all_last _ part25_1578)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_298)
                        (all_last _ part25_1322))
                      (all_step (c := 0) _
                        (all_last _ part25_810)
                        (all_last _ part25_1834))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_170)
                        (all_last _ part25_1194))
                      (all_step (c := 0) _
                        (all_last _ part25_682)
                        (all_last _ part25_1706)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_426)
                        (all_last _ part25_1450))
                      (all_step (c := 0) _
                        (all_last _ part25_938)
                        (all_last _ part25_1962)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_106)
                        (all_last _ part25_1130))
                      (all_step (c := 0) _
                        (all_last _ part25_618)
                        (all_last _ part25_1642)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_362)
                        (all_last _ part25_1386))
                      (all_step (c := 0) _
                        (all_last _ part25_874)
                        (all_last _ part25_1898))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_234)
                        (all_last _ part25_1258))
                      (all_step (c := 0) _
                        (all_last _ part25_746)
                        (all_last _ part25_1770)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_490)
                        (all_last _ part25_1514))
                      (all_step (c := 0) _
                        (all_last _ part25_1002)
                        (all_last _ part25_2026)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_26)
                        (all_last _ part25_1050))
                      (all_step (c := 0) _
                        (all_last _ part25_538)
                        (all_last _ part25_1562)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_282)
                        (all_last _ part25_1306))
                      (all_step (c := 0) _
                        (all_last _ part25_794)
                        (all_last _ part25_1818))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_154)
                        (all_last _ part25_1178))
                      (all_step (c := 0) _
                        (all_last _ part25_666)
                        (all_last _ part25_1690)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_410)
                        (all_last _ part25_1434))
                      (all_step (c := 0) _
                        (all_last _ part25_922)
                        (all_last _ part25_1946)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_90)
                        (all_last _ part25_1114))
                      (all_step (c := 0) _
                        (all_last _ part25_602)
                        (all_last _ part25_1626)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_346)
                        (all_last _ part25_1370))
                      (all_step (c := 0) _
                        (all_last _ part25_858)
                        (all_last _ part25_1882))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_218)
                        (all_last _ part25_1242))
                      (all_step (c := 0) _
                        (all_last _ part25_730)
                        (all_last _ part25_1754)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_474)
                        (all_last _ part25_1498))
                      (all_step (c := 0) _
                        (all_last _ part25_986)
                        (all_last _ part25_2010))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_58)
                        (all_last _ part25_1082))
                      (all_step (c := 0) _
                        (all_last _ part25_570)
                        (all_last _ part25_1594)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_314)
                        (all_last _ part25_1338))
                      (all_step (c := 0) _
                        (all_last _ part25_826)
                        (all_last _ part25_1850))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_186)
                        (all_last _ part25_1210))
                      (all_step (c := 0) _
                        (all_last _ part25_698)
                        (all_last _ part25_1722)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_442)
                        (all_last _ part25_1466))
                      (all_step (c := 0) _
                        (all_last _ part25_954)
                        (all_last _ part25_1978)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_122)
                        (all_last _ part25_1146))
                      (all_step (c := 0) _
                        (all_last _ part25_634)
                        (all_last _ part25_1658)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_378)
                        (all_last _ part25_1402))
                      (all_step (c := 0) _
                        (all_last _ part25_890)
                        (all_last _ part25_1914))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_250)
                        (all_last _ part25_1274))
                      (all_step (c := 0) _
                        (all_last _ part25_762)
                        (all_last _ part25_1786)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_506)
                        (all_last _ part25_1530))
                      (all_step (c := 0) _
                        (all_last _ part25_1018)
                        (all_last _ part25_2042)))))))))
        (all_step (c := 7) _
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_6)
                        (all_last _ part25_1030))
                      (all_step (c := 0) _
                        (all_last _ part25_518)
                        (all_last _ part25_1542)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_262)
                        (all_last _ part25_1286))
                      (all_step (c := 0) _
                        (all_last _ part25_774)
                        (all_last _ part25_1798))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_134)
                        (all_last _ part25_1158))
                      (all_step (c := 0) _
                        (all_last _ part25_646)
                        (all_last _ part25_1670)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_390)
                        (all_last _ part25_1414))
                      (all_step (c := 0) _
                        (all_last _ part25_902)
                        (all_last _ part25_1926)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_70)
                        (all_last _ part25_1094))
                      (all_step (c := 0) _
                        (all_last _ part25_582)
                        (all_last _ part25_1606)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_326)
                        (all_last _ part25_1350))
                      (all_step (c := 0) _
                        (all_last _ part25_838)
                        (all_last _ part25_1862))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_198)
                        (all_last _ part25_1222))
                      (all_step (c := 0) _
                        (all_last _ part25_710)
                        (all_last _ part25_1734)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_454)
                        (all_last _ part25_1478))
                      (all_step (c := 0) _
                        (all_last _ part25_966)
                        (all_last _ part25_1990))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_38)
                        (all_last _ part25_1062))
                      (all_step (c := 0) _
                        (all_last _ part25_550)
                        (all_last _ part25_1574)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_294)
                        (all_last _ part25_1318))
                      (all_step (c := 0) _
                        (all_last _ part25_806)
                        (all_last _ part25_1830))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_166)
                        (all_last _ part25_1190))
                      (all_step (c := 0) _
                        (all_last _ part25_678)
                        (all_last _ part25_1702)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_422)
                        (all_last _ part25_1446))
                      (all_step (c := 0) _
                        (all_last _ part25_934)
                        (all_last _ part25_1958)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_102)
                        (all_last _ part25_1126))
                      (all_step (c := 0) _
                        (all_last _ part25_614)
                        (all_last _ part25_1638)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_358)
                        (all_last _ part25_1382))
                      (all_step (c := 0) _
                        (all_last _ part25_870)
                        (all_last _ part25_1894))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_230)
                        (all_last _ part25_1254))
                      (all_step (c := 0) _
                        (all_last _ part25_742)
                        (all_last _ part25_1766)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_486)
                        (all_last _ part25_1510))
                      (all_step (c := 0) _
                        (all_last _ part25_998)
                        (all_last _ part25_2022)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_22)
                        (all_last _ part25_1046))
                      (all_step (c := 0) _
                        (all_last _ part25_534)
                        (all_last _ part25_1558)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_278)
                        (all_last _ part25_1302))
                      (all_step (c := 0) _
                        (all_last _ part25_790)
                        (all_last _ part25_1814))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_150)
                        (all_last _ part25_1174))
                      (all_step (c := 0) _
                        (all_last _ part25_662)
                        (all_last _ part25_1686)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_406)
                        (all_last _ part25_1430))
                      (all_step (c := 0) _
                        (all_last _ part25_918)
                        (all_last _ part25_1942)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_86)
                        (all_last _ part25_1110))
                      (all_step (c := 0) _
                        (all_last _ part25_598)
                        (all_last _ part25_1622)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_342)
                        (all_last _ part25_1366))
                      (all_step (c := 0) _
                        (all_last _ part25_854)
                        (all_last _ part25_1878))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_214)
                        (all_last _ part25_1238))
                      (all_step (c := 0) _
                        (all_last _ part25_726)
                        (all_last _ part25_1750)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_470)
                        (all_last _ part25_1494))
                      (all_step (c := 0) _
                        (all_last _ part25_982)
                        (all_last _ part25_2006))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_54)
                        (all_last _ part25_1078))
                      (all_step (c := 0) _
                        (all_last _ part25_566)
                        (all_last _ part25_1590)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_310)
                        (all_last _ part25_1334))
                      (all_step (c := 0) _
                        (all_last _ part25_822)
                        (all_last _ part25_1846))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_182)
                        (all_last _ part25_1206))
                      (all_step (c := 0) _
                        (all_last _ part25_694)
                        (all_last _ part25_1718)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_438)
                        (all_last _ part25_1462))
                      (all_step (c := 0) _
                        (all_last _ part25_950)
                        (all_last _ part25_1974)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_118)
                        (all_last _ part25_1142))
                      (all_step (c := 0) _
                        (all_last _ part25_630)
                        (all_last _ part25_1654)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_374)
                        (all_last _ part25_1398))
                      (all_step (c := 0) _
                        (all_last _ part25_886)
                        (all_last _ part25_1910))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_246)
                        (all_last _ part25_1270))
                      (all_step (c := 0) _
                        (all_last _ part25_758)
                        (all_last _ part25_1782)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_502)
                        (all_last _ part25_1526))
                      (all_step (c := 0) _
                        (all_last _ part25_1014)
                        (all_last _ part25_2038))))))))
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_14)
                        (all_last _ part25_1038))
                      (all_step (c := 0) _
                        (all_last _ part25_526)
                        (all_last _ part25_1550)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_270)
                        (all_last _ part25_1294))
                      (all_step (c := 0) _
                        (all_last _ part25_782)
                        (all_last _ part25_1806))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_142)
                        (all_last _ part25_1166))
                      (all_step (c := 0) _
                        (all_last _ part25_654)
                        (all_last _ part25_1678)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_398)
                        (all_last _ part25_1422))
                      (all_step (c := 0) _
                        (all_last _ part25_910)
                        (all_last _ part25_1934)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_78)
                        (all_last _ part25_1102))
                      (all_step (c := 0) _
                        (all_last _ part25_590)
                        (all_last _ part25_1614)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_334)
                        (all_last _ part25_1358))
                      (all_step (c := 0) _
                        (all_last _ part25_846)
                        (all_last _ part25_1870))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_206)
                        (all_last _ part25_1230))
                      (all_step (c := 0) _
                        (all_last _ part25_718)
                        (all_last _ part25_1742)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_462)
                        (all_last _ part25_1486))
                      (all_step (c := 0) _
                        (all_last _ part25_974)
                        (all_last _ part25_1998))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_46)
                        (all_last _ part25_1070))
                      (all_step (c := 0) _
                        (all_last _ part25_558)
                        (all_last _ part25_1582)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_302)
                        (all_last _ part25_1326))
                      (all_step (c := 0) _
                        (all_last _ part25_814)
                        (all_last _ part25_1838))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_174)
                        (all_last _ part25_1198))
                      (all_step (c := 0) _
                        (all_last _ part25_686)
                        (all_last _ part25_1710)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_430)
                        (all_last _ part25_1454))
                      (all_step (c := 0) _
                        (all_last _ part25_942)
                        (all_last _ part25_1966)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_110)
                        (all_last _ part25_1134))
                      (all_step (c := 0) _
                        (all_last _ part25_622)
                        (all_last _ part25_1646)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_366)
                        (all_last _ part25_1390))
                      (all_step (c := 0) _
                        (all_last _ part25_878)
                        (all_last _ part25_1902))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_238)
                        (all_last _ part25_1262))
                      (all_step (c := 0) _
                        (all_last _ part25_750)
                        (all_last _ part25_1774)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_494)
                        (all_last _ part25_1518))
                      (all_step (c := 0) _
                        (all_last _ part25_1006)
                        (all_last _ part25_2030)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_30)
                        (all_last _ part25_1054))
                      (all_step (c := 0) _
                        (all_last _ part25_542)
                        (all_last _ part25_1566)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_286)
                        (all_last _ part25_1310))
                      (all_step (c := 0) _
                        (all_last _ part25_798)
                        (all_last _ part25_1822))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_158)
                        (all_last _ part25_1182))
                      (all_step (c := 0) _
                        (all_last _ part25_670)
                        (all_last _ part25_1694)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_414)
                        (all_last _ part25_1438))
                      (all_step (c := 0) _
                        (all_last _ part25_926)
                        (all_last _ part25_1950)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_94)
                        (all_last _ part25_1118))
                      (all_step (c := 0) _
                        (all_last _ part25_606)
                        (all_last _ part25_1630)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_350)
                        (all_last _ part25_1374))
                      (all_step (c := 0) _
                        (all_last _ part25_862)
                        (all_last _ part25_1886))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_222)
                        (all_last _ part25_1246))
                      (all_step (c := 0) _
                        (all_last _ part25_734)
                        (all_last _ part25_1758)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_478)
                        (all_last _ part25_1502))
                      (all_step (c := 0) _
                        (all_last _ part25_990)
                        (all_last _ part25_2014))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_62)
                        (all_last _ part25_1086))
                      (all_step (c := 0) _
                        (all_last _ part25_574)
                        (all_last _ part25_1598)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_318)
                        (all_last _ part25_1342))
                      (all_step (c := 0) _
                        (all_last _ part25_830)
                        (all_last _ part25_1854))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_190)
                        (all_last _ part25_1214))
                      (all_step (c := 0) _
                        (all_last _ part25_702)
                        (all_last _ part25_1726)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_446)
                        (all_last _ part25_1470))
                      (all_step (c := 0) _
                        (all_last _ part25_958)
                        (all_last _ part25_1982)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_126)
                        (all_last _ part25_1150))
                      (all_step (c := 0) _
                        (all_last _ part25_638)
                        (all_last _ part25_1662)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_382)
                        (all_last _ part25_1406))
                      (all_step (c := 0) _
                        (all_last _ part25_894)
                        (all_last _ part25_1918))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_254)
                        (all_last _ part25_1278))
                      (all_step (c := 0) _
                        (all_last _ part25_766)
                        (all_last _ part25_1790)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_510)
                        (all_last _ part25_1534))
                      (all_step (c := 0) _
                        (all_last _ part25_1022)
                        (all_last _ part25_2046)))))))))))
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
                        (all_last _ part25_1)
                        (all_last _ part25_1025))
                      (all_step (c := 0) _
                        (all_last _ part25_513)
                        (all_last _ part25_1537)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_257)
                        (all_last _ part25_1281))
                      (all_step (c := 0) _
                        (all_last _ part25_769)
                        (all_last _ part25_1793))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_129)
                        (all_last _ part25_1153))
                      (all_step (c := 0) _
                        (all_last _ part25_641)
                        (all_last _ part25_1665)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_385)
                        (all_last _ part25_1409))
                      (all_step (c := 0) _
                        (all_last _ part25_897)
                        (all_last _ part25_1921)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_65)
                        (all_last _ part25_1089))
                      (all_step (c := 0) _
                        (all_last _ part25_577)
                        (all_last _ part25_1601)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_321)
                        (all_last _ part25_1345))
                      (all_step (c := 0) _
                        (all_last _ part25_833)
                        (all_last _ part25_1857))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_193)
                        (all_last _ part25_1217))
                      (all_step (c := 0) _
                        (all_last _ part25_705)
                        (all_last _ part25_1729)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_449)
                        (all_last _ part25_1473))
                      (all_step (c := 0) _
                        (all_last _ part25_961)
                        (all_last _ part25_1985))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_33)
                        (all_last _ part25_1057))
                      (all_step (c := 0) _
                        (all_last _ part25_545)
                        (all_last _ part25_1569)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_289)
                        (all_last _ part25_1313))
                      (all_step (c := 0) _
                        (all_last _ part25_801)
                        (all_last _ part25_1825))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_161)
                        (all_last _ part25_1185))
                      (all_step (c := 0) _
                        (all_last _ part25_673)
                        (all_last _ part25_1697)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_417)
                        (all_last _ part25_1441))
                      (all_step (c := 0) _
                        (all_last _ part25_929)
                        (all_last _ part25_1953)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_97)
                        (all_last _ part25_1121))
                      (all_step (c := 0) _
                        (all_last _ part25_609)
                        (all_last _ part25_1633)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_353)
                        (all_last _ part25_1377))
                      (all_step (c := 0) _
                        (all_last _ part25_865)
                        (all_last _ part25_1889))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_225)
                        (all_last _ part25_1249))
                      (all_step (c := 0) _
                        (all_last _ part25_737)
                        (all_last _ part25_1761)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_481)
                        (all_last _ part25_1505))
                      (all_step (c := 0) _
                        (all_last _ part25_993)
                        (all_last _ part25_2017)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_17)
                        (all_last _ part25_1041))
                      (all_step (c := 0) _
                        (all_last _ part25_529)
                        (all_last _ part25_1553)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_273)
                        (all_last _ part25_1297))
                      (all_step (c := 0) _
                        (all_last _ part25_785)
                        (all_last _ part25_1809))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_145)
                        (all_last _ part25_1169))
                      (all_step (c := 0) _
                        (all_last _ part25_657)
                        (all_last _ part25_1681)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_401)
                        (all_last _ part25_1425))
                      (all_step (c := 0) _
                        (all_last _ part25_913)
                        (all_last _ part25_1937)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_81)
                        (all_last _ part25_1105))
                      (all_step (c := 0) _
                        (all_last _ part25_593)
                        (all_last _ part25_1617)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_337)
                        (all_last _ part25_1361))
                      (all_step (c := 0) _
                        (all_last _ part25_849)
                        (all_last _ part25_1873))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_209)
                        (all_last _ part25_1233))
                      (all_step (c := 0) _
                        (all_last _ part25_721)
                        (all_last _ part25_1745)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_465)
                        (all_last _ part25_1489))
                      (all_step (c := 0) _
                        (all_last _ part25_977)
                        (all_last _ part25_2001))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_49)
                        (all_last _ part25_1073))
                      (all_step (c := 0) _
                        (all_last _ part25_561)
                        (all_last _ part25_1585)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_305)
                        (all_last _ part25_1329))
                      (all_step (c := 0) _
                        (all_last _ part25_817)
                        (all_last _ part25_1841))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_177)
                        (all_last _ part25_1201))
                      (all_step (c := 0) _
                        (all_last _ part25_689)
                        (all_last _ part25_1713)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_433)
                        (all_last _ part25_1457))
                      (all_step (c := 0) _
                        (all_last _ part25_945)
                        (all_last _ part25_1969)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_113)
                        (all_last _ part25_1137))
                      (all_step (c := 0) _
                        (all_last _ part25_625)
                        (all_last _ part25_1649)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_369)
                        (all_last _ part25_1393))
                      (all_step (c := 0) _
                        (all_last _ part25_881)
                        (all_last _ part25_1905))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_241)
                        (all_last _ part25_1265))
                      (all_step (c := 0) _
                        (all_last _ part25_753)
                        (all_last _ part25_1777)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_497)
                        (all_last _ part25_1521))
                      (all_step (c := 0) _
                        (all_last _ part25_1009)
                        (all_last _ part25_2033))))))))
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_9)
                        (all_last _ part25_1033))
                      (all_step (c := 0) _
                        (all_last _ part25_521)
                        (all_last _ part25_1545)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_265)
                        (all_last _ part25_1289))
                      (all_step (c := 0) _
                        (all_last _ part25_777)
                        (all_last _ part25_1801))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_137)
                        (all_last _ part25_1161))
                      (all_step (c := 0) _
                        (all_last _ part25_649)
                        (all_last _ part25_1673)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_393)
                        (all_last _ part25_1417))
                      (all_step (c := 0) _
                        (all_last _ part25_905)
                        (all_last _ part25_1929)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_73)
                        (all_last _ part25_1097))
                      (all_step (c := 0) _
                        (all_last _ part25_585)
                        (all_last _ part25_1609)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_329)
                        (all_last _ part25_1353))
                      (all_step (c := 0) _
                        (all_last _ part25_841)
                        (all_last _ part25_1865))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_201)
                        (all_last _ part25_1225))
                      (all_step (c := 0) _
                        (all_last _ part25_713)
                        (all_last _ part25_1737)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_457)
                        (all_last _ part25_1481))
                      (all_step (c := 0) _
                        (all_last _ part25_969)
                        (all_last _ part25_1993))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_41)
                        (all_last _ part25_1065))
                      (all_step (c := 0) _
                        (all_last _ part25_553)
                        (all_last _ part25_1577)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_297)
                        (all_last _ part25_1321))
                      (all_step (c := 0) _
                        (all_last _ part25_809)
                        (all_last _ part25_1833))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_169)
                        (all_last _ part25_1193))
                      (all_step (c := 0) _
                        (all_last _ part25_681)
                        (all_last _ part25_1705)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_425)
                        (all_last _ part25_1449))
                      (all_step (c := 0) _
                        (all_last _ part25_937)
                        (all_last _ part25_1961)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_105)
                        (all_last _ part25_1129))
                      (all_step (c := 0) _
                        (all_last _ part25_617)
                        (all_last _ part25_1641)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_361)
                        (all_last _ part25_1385))
                      (all_step (c := 0) _
                        (all_last _ part25_873)
                        (all_last _ part25_1897))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_233)
                        (all_last _ part25_1257))
                      (all_step (c := 0) _
                        (all_last _ part25_745)
                        (all_last _ part25_1769)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_489)
                        (all_last _ part25_1513))
                      (all_step (c := 0) _
                        (all_last _ part25_1001)
                        (all_last _ part25_2025)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_25)
                        (all_last _ part25_1049))
                      (all_step (c := 0) _
                        (all_last _ part25_537)
                        (all_last _ part25_1561)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_281)
                        (all_last _ part25_1305))
                      (all_step (c := 0) _
                        (all_last _ part25_793)
                        (all_last _ part25_1817))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_153)
                        (all_last _ part25_1177))
                      (all_step (c := 0) _
                        (all_last _ part25_665)
                        (all_last _ part25_1689)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_409)
                        (all_last _ part25_1433))
                      (all_step (c := 0) _
                        (all_last _ part25_921)
                        (all_last _ part25_1945)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_89)
                        (all_last _ part25_1113))
                      (all_step (c := 0) _
                        (all_last _ part25_601)
                        (all_last _ part25_1625)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_345)
                        (all_last _ part25_1369))
                      (all_step (c := 0) _
                        (all_last _ part25_857)
                        (all_last _ part25_1881))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_217)
                        (all_last _ part25_1241))
                      (all_step (c := 0) _
                        (all_last _ part25_729)
                        (all_last _ part25_1753)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_473)
                        (all_last _ part25_1497))
                      (all_step (c := 0) _
                        (all_last _ part25_985)
                        (all_last _ part25_2009))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_57)
                        (all_last _ part25_1081))
                      (all_step (c := 0) _
                        (all_last _ part25_569)
                        (all_last _ part25_1593)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_313)
                        (all_last _ part25_1337))
                      (all_step (c := 0) _
                        (all_last _ part25_825)
                        (all_last _ part25_1849))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_185)
                        (all_last _ part25_1209))
                      (all_step (c := 0) _
                        (all_last _ part25_697)
                        (all_last _ part25_1721)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_441)
                        (all_last _ part25_1465))
                      (all_step (c := 0) _
                        (all_last _ part25_953)
                        (all_last _ part25_1977)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_121)
                        (all_last _ part25_1145))
                      (all_step (c := 0) _
                        (all_last _ part25_633)
                        (all_last _ part25_1657)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_377)
                        (all_last _ part25_1401))
                      (all_step (c := 0) _
                        (all_last _ part25_889)
                        (all_last _ part25_1913))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_249)
                        (all_last _ part25_1273))
                      (all_step (c := 0) _
                        (all_last _ part25_761)
                        (all_last _ part25_1785)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_505)
                        (all_last _ part25_1529))
                      (all_step (c := 0) _
                        (all_last _ part25_1017)
                        (all_last _ part25_2041)))))))))
        (all_step (c := 7) _
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_5)
                        (all_last _ part25_1029))
                      (all_step (c := 0) _
                        (all_last _ part25_517)
                        (all_last _ part25_1541)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_261)
                        (all_last _ part25_1285))
                      (all_step (c := 0) _
                        (all_last _ part25_773)
                        (all_last _ part25_1797))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_133)
                        (all_last _ part25_1157))
                      (all_step (c := 0) _
                        (all_last _ part25_645)
                        (all_last _ part25_1669)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_389)
                        (all_last _ part25_1413))
                      (all_step (c := 0) _
                        (all_last _ part25_901)
                        (all_last _ part25_1925)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_69)
                        (all_last _ part25_1093))
                      (all_step (c := 0) _
                        (all_last _ part25_581)
                        (all_last _ part25_1605)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_325)
                        (all_last _ part25_1349))
                      (all_step (c := 0) _
                        (all_last _ part25_837)
                        (all_last _ part25_1861))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_197)
                        (all_last _ part25_1221))
                      (all_step (c := 0) _
                        (all_last _ part25_709)
                        (all_last _ part25_1733)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_453)
                        (all_last _ part25_1477))
                      (all_step (c := 0) _
                        (all_last _ part25_965)
                        (all_last _ part25_1989))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_37)
                        (all_last _ part25_1061))
                      (all_step (c := 0) _
                        (all_last _ part25_549)
                        (all_last _ part25_1573)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_293)
                        (all_last _ part25_1317))
                      (all_step (c := 0) _
                        (all_last _ part25_805)
                        (all_last _ part25_1829))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_165)
                        (all_last _ part25_1189))
                      (all_step (c := 0) _
                        (all_last _ part25_677)
                        (all_last _ part25_1701)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_421)
                        (all_last _ part25_1445))
                      (all_step (c := 0) _
                        (all_last _ part25_933)
                        (all_last _ part25_1957)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_101)
                        (all_last _ part25_1125))
                      (all_step (c := 0) _
                        (all_last _ part25_613)
                        (all_last _ part25_1637)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_357)
                        (all_last _ part25_1381))
                      (all_step (c := 0) _
                        (all_last _ part25_869)
                        (all_last _ part25_1893))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_229)
                        (all_last _ part25_1253))
                      (all_step (c := 0) _
                        (all_last _ part25_741)
                        (all_last _ part25_1765)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_485)
                        (all_last _ part25_1509))
                      (all_step (c := 0) _
                        (all_last _ part25_997)
                        (all_last _ part25_2021)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_21)
                        (all_last _ part25_1045))
                      (all_step (c := 0) _
                        (all_last _ part25_533)
                        (all_last _ part25_1557)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_277)
                        (all_last _ part25_1301))
                      (all_step (c := 0) _
                        (all_last _ part25_789)
                        (all_last _ part25_1813))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_149)
                        (all_last _ part25_1173))
                      (all_step (c := 0) _
                        (all_last _ part25_661)
                        (all_last _ part25_1685)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_405)
                        (all_last _ part25_1429))
                      (all_step (c := 0) _
                        (all_last _ part25_917)
                        (all_last _ part25_1941)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_85)
                        (all_last _ part25_1109))
                      (all_step (c := 0) _
                        (all_last _ part25_597)
                        (all_last _ part25_1621)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_341)
                        (all_last _ part25_1365))
                      (all_step (c := 0) _
                        (all_last _ part25_853)
                        (all_last _ part25_1877))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_213)
                        (all_last _ part25_1237))
                      (all_step (c := 0) _
                        (all_last _ part25_725)
                        (all_last _ part25_1749)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_469)
                        (all_last _ part25_1493))
                      (all_step (c := 0) _
                        (all_last _ part25_981)
                        (all_last _ part25_2005))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_53)
                        (all_last _ part25_1077))
                      (all_step (c := 0) _
                        (all_last _ part25_565)
                        (all_last _ part25_1589)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_309)
                        (all_last _ part25_1333))
                      (all_step (c := 0) _
                        (all_last _ part25_821)
                        (all_last _ part25_1845))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_181)
                        (all_last _ part25_1205))
                      (all_step (c := 0) _
                        (all_last _ part25_693)
                        (all_last _ part25_1717)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_437)
                        (all_last _ part25_1461))
                      (all_step (c := 0) _
                        (all_last _ part25_949)
                        (all_last _ part25_1973)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_117)
                        (all_last _ part25_1141))
                      (all_step (c := 0) _
                        (all_last _ part25_629)
                        (all_last _ part25_1653)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_373)
                        (all_last _ part25_1397))
                      (all_step (c := 0) _
                        (all_last _ part25_885)
                        (all_last _ part25_1909))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_245)
                        (all_last _ part25_1269))
                      (all_step (c := 0) _
                        (all_last _ part25_757)
                        (all_last _ part25_1781)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_501)
                        (all_last _ part25_1525))
                      (all_step (c := 0) _
                        (all_last _ part25_1013)
                        (all_last _ part25_2037))))))))
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_13)
                        (all_last _ part25_1037))
                      (all_step (c := 0) _
                        (all_last _ part25_525)
                        (all_last _ part25_1549)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_269)
                        (all_last _ part25_1293))
                      (all_step (c := 0) _
                        (all_last _ part25_781)
                        (all_last _ part25_1805))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_141)
                        (all_last _ part25_1165))
                      (all_step (c := 0) _
                        (all_last _ part25_653)
                        (all_last _ part25_1677)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_397)
                        (all_last _ part25_1421))
                      (all_step (c := 0) _
                        (all_last _ part25_909)
                        (all_last _ part25_1933)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_77)
                        (all_last _ part25_1101))
                      (all_step (c := 0) _
                        (all_last _ part25_589)
                        (all_last _ part25_1613)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_333)
                        (all_last _ part25_1357))
                      (all_step (c := 0) _
                        (all_last _ part25_845)
                        (all_last _ part25_1869))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_205)
                        (all_last _ part25_1229))
                      (all_step (c := 0) _
                        (all_last _ part25_717)
                        (all_last _ part25_1741)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_461)
                        (all_last _ part25_1485))
                      (all_step (c := 0) _
                        (all_last _ part25_973)
                        (all_last _ part25_1997))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_45)
                        (all_last _ part25_1069))
                      (all_step (c := 0) _
                        (all_last _ part25_557)
                        (all_last _ part25_1581)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_301)
                        (all_last _ part25_1325))
                      (all_step (c := 0) _
                        (all_last _ part25_813)
                        (all_last _ part25_1837))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_173)
                        (all_last _ part25_1197))
                      (all_step (c := 0) _
                        (all_last _ part25_685)
                        (all_last _ part25_1709)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_429)
                        (all_last _ part25_1453))
                      (all_step (c := 0) _
                        (all_last _ part25_941)
                        (all_last _ part25_1965)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_109)
                        (all_last _ part25_1133))
                      (all_step (c := 0) _
                        (all_last _ part25_621)
                        (all_last _ part25_1645)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_365)
                        (all_last _ part25_1389))
                      (all_step (c := 0) _
                        (all_last _ part25_877)
                        (all_last _ part25_1901))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_237)
                        (all_last _ part25_1261))
                      (all_step (c := 0) _
                        (all_last _ part25_749)
                        (all_last _ part25_1773)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_493)
                        (all_last _ part25_1517))
                      (all_step (c := 0) _
                        (all_last _ part25_1005)
                        (all_last _ part25_2029)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_29)
                        (all_last _ part25_1053))
                      (all_step (c := 0) _
                        (all_last _ part25_541)
                        (all_last _ part25_1565)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_285)
                        (all_last _ part25_1309))
                      (all_step (c := 0) _
                        (all_last _ part25_797)
                        (all_last _ part25_1821))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_157)
                        (all_last _ part25_1181))
                      (all_step (c := 0) _
                        (all_last _ part25_669)
                        (all_last _ part25_1693)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_413)
                        (all_last _ part25_1437))
                      (all_step (c := 0) _
                        (all_last _ part25_925)
                        (all_last _ part25_1949)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_93)
                        (all_last _ part25_1117))
                      (all_step (c := 0) _
                        (all_last _ part25_605)
                        (all_last _ part25_1629)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_349)
                        (all_last _ part25_1373))
                      (all_step (c := 0) _
                        (all_last _ part25_861)
                        (all_last _ part25_1885))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_221)
                        (all_last _ part25_1245))
                      (all_step (c := 0) _
                        (all_last _ part25_733)
                        (all_last _ part25_1757)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_477)
                        (all_last _ part25_1501))
                      (all_step (c := 0) _
                        (all_last _ part25_989)
                        (all_last _ part25_2013))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_61)
                        (all_last _ part25_1085))
                      (all_step (c := 0) _
                        (all_last _ part25_573)
                        (all_last _ part25_1597)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_317)
                        (all_last _ part25_1341))
                      (all_step (c := 0) _
                        (all_last _ part25_829)
                        (all_last _ part25_1853))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_189)
                        (all_last _ part25_1213))
                      (all_step (c := 0) _
                        (all_last _ part25_701)
                        (all_last _ part25_1725)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_445)
                        (all_last _ part25_1469))
                      (all_step (c := 0) _
                        (all_last _ part25_957)
                        (all_last _ part25_1981)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_125)
                        (all_last _ part25_1149))
                      (all_step (c := 0) _
                        (all_last _ part25_637)
                        (all_last _ part25_1661)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_381)
                        (all_last _ part25_1405))
                      (all_step (c := 0) _
                        (all_last _ part25_893)
                        (all_last _ part25_1917))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_253)
                        (all_last _ part25_1277))
                      (all_step (c := 0) _
                        (all_last _ part25_765)
                        (all_last _ part25_1789)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_509)
                        (all_last _ part25_1533))
                      (all_step (c := 0) _
                        (all_last _ part25_1021)
                        (all_last _ part25_2045))))))))))
      (all_step (c := 8) _
        (all_step (c := 7) _
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_3)
                        (all_last _ part25_1027))
                      (all_step (c := 0) _
                        (all_last _ part25_515)
                        (all_last _ part25_1539)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_259)
                        (all_last _ part25_1283))
                      (all_step (c := 0) _
                        (all_last _ part25_771)
                        (all_last _ part25_1795))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_131)
                        (all_last _ part25_1155))
                      (all_step (c := 0) _
                        (all_last _ part25_643)
                        (all_last _ part25_1667)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_387)
                        (all_last _ part25_1411))
                      (all_step (c := 0) _
                        (all_last _ part25_899)
                        (all_last _ part25_1923)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_67)
                        (all_last _ part25_1091))
                      (all_step (c := 0) _
                        (all_last _ part25_579)
                        (all_last _ part25_1603)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_323)
                        (all_last _ part25_1347))
                      (all_step (c := 0) _
                        (all_last _ part25_835)
                        (all_last _ part25_1859))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_195)
                        (all_last _ part25_1219))
                      (all_step (c := 0) _
                        (all_last _ part25_707)
                        (all_last _ part25_1731)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_451)
                        (all_last _ part25_1475))
                      (all_step (c := 0) _
                        (all_last _ part25_963)
                        (all_last _ part25_1987))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_35)
                        (all_last _ part25_1059))
                      (all_step (c := 0) _
                        (all_last _ part25_547)
                        (all_last _ part25_1571)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_291)
                        (all_last _ part25_1315))
                      (all_step (c := 0) _
                        (all_last _ part25_803)
                        (all_last _ part25_1827))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_163)
                        (all_last _ part25_1187))
                      (all_step (c := 0) _
                        (all_last _ part25_675)
                        (all_last _ part25_1699)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_419)
                        (all_last _ part25_1443))
                      (all_step (c := 0) _
                        (all_last _ part25_931)
                        (all_last _ part25_1955)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_99)
                        (all_last _ part25_1123))
                      (all_step (c := 0) _
                        (all_last _ part25_611)
                        (all_last _ part25_1635)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_355)
                        (all_last _ part25_1379))
                      (all_step (c := 0) _
                        (all_last _ part25_867)
                        (all_last _ part25_1891))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_227)
                        (all_last _ part25_1251))
                      (all_step (c := 0) _
                        (all_last _ part25_739)
                        (all_last _ part25_1763)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_483)
                        (all_last _ part25_1507))
                      (all_step (c := 0) _
                        (all_last _ part25_995)
                        (all_last _ part25_2019)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_19)
                        (all_last _ part25_1043))
                      (all_step (c := 0) _
                        (all_last _ part25_531)
                        (all_last _ part25_1555)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_275)
                        (all_last _ part25_1299))
                      (all_step (c := 0) _
                        (all_last _ part25_787)
                        (all_last _ part25_1811))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_147)
                        (all_last _ part25_1171))
                      (all_step (c := 0) _
                        (all_last _ part25_659)
                        (all_last _ part25_1683)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_403)
                        (all_last _ part25_1427))
                      (all_step (c := 0) _
                        (all_last _ part25_915)
                        (all_last _ part25_1939)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_83)
                        (all_last _ part25_1107))
                      (all_step (c := 0) _
                        (all_last _ part25_595)
                        (all_last _ part25_1619)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_339)
                        (all_last _ part25_1363))
                      (all_step (c := 0) _
                        (all_last _ part25_851)
                        (all_last _ part25_1875))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_211)
                        (all_last _ part25_1235))
                      (all_step (c := 0) _
                        (all_last _ part25_723)
                        (all_last _ part25_1747)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_467)
                        (all_last _ part25_1491))
                      (all_step (c := 0) _
                        (all_last _ part25_979)
                        (all_last _ part25_2003))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_51)
                        (all_last _ part25_1075))
                      (all_step (c := 0) _
                        (all_last _ part25_563)
                        (all_last _ part25_1587)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_307)
                        (all_last _ part25_1331))
                      (all_step (c := 0) _
                        (all_last _ part25_819)
                        (all_last _ part25_1843))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_179)
                        (all_last _ part25_1203))
                      (all_step (c := 0) _
                        (all_last _ part25_691)
                        (all_last _ part25_1715)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_435)
                        (all_last _ part25_1459))
                      (all_step (c := 0) _
                        (all_last _ part25_947)
                        (all_last _ part25_1971)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_115)
                        (all_last _ part25_1139))
                      (all_step (c := 0) _
                        (all_last _ part25_627)
                        (all_last _ part25_1651)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_371)
                        (all_last _ part25_1395))
                      (all_step (c := 0) _
                        (all_last _ part25_883)
                        (all_last _ part25_1907))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_243)
                        (all_last _ part25_1267))
                      (all_step (c := 0) _
                        (all_last _ part25_755)
                        (all_last _ part25_1779)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_499)
                        (all_last _ part25_1523))
                      (all_step (c := 0) _
                        (all_last _ part25_1011)
                        (all_last _ part25_2035))))))))
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_11)
                        (all_last _ part25_1035))
                      (all_step (c := 0) _
                        (all_last _ part25_523)
                        (all_last _ part25_1547)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_267)
                        (all_last _ part25_1291))
                      (all_step (c := 0) _
                        (all_last _ part25_779)
                        (all_last _ part25_1803))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_139)
                        (all_last _ part25_1163))
                      (all_step (c := 0) _
                        (all_last _ part25_651)
                        (all_last _ part25_1675)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_395)
                        (all_last _ part25_1419))
                      (all_step (c := 0) _
                        (all_last _ part25_907)
                        (all_last _ part25_1931)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_75)
                        (all_last _ part25_1099))
                      (all_step (c := 0) _
                        (all_last _ part25_587)
                        (all_last _ part25_1611)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_331)
                        (all_last _ part25_1355))
                      (all_step (c := 0) _
                        (all_last _ part25_843)
                        (all_last _ part25_1867))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_203)
                        (all_last _ part25_1227))
                      (all_step (c := 0) _
                        (all_last _ part25_715)
                        (all_last _ part25_1739)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_459)
                        (all_last _ part25_1483))
                      (all_step (c := 0) _
                        (all_last _ part25_971)
                        (all_last _ part25_1995))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_43)
                        (all_last _ part25_1067))
                      (all_step (c := 0) _
                        (all_last _ part25_555)
                        (all_last _ part25_1579)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_299)
                        (all_last _ part25_1323))
                      (all_step (c := 0) _
                        (all_last _ part25_811)
                        (all_last _ part25_1835))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_171)
                        (all_last _ part25_1195))
                      (all_step (c := 0) _
                        (all_last _ part25_683)
                        (all_last _ part25_1707)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_427)
                        (all_last _ part25_1451))
                      (all_step (c := 0) _
                        (all_last _ part25_939)
                        (all_last _ part25_1963)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_107)
                        (all_last _ part25_1131))
                      (all_step (c := 0) _
                        (all_last _ part25_619)
                        (all_last _ part25_1643)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_363)
                        (all_last _ part25_1387))
                      (all_step (c := 0) _
                        (all_last _ part25_875)
                        (all_last _ part25_1899))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_235)
                        (all_last _ part25_1259))
                      (all_step (c := 0) _
                        (all_last _ part25_747)
                        (all_last _ part25_1771)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_491)
                        (all_last _ part25_1515))
                      (all_step (c := 0) _
                        (all_last _ part25_1003)
                        (all_last _ part25_2027)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_27)
                        (all_last _ part25_1051))
                      (all_step (c := 0) _
                        (all_last _ part25_539)
                        (all_last _ part25_1563)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_283)
                        (all_last _ part25_1307))
                      (all_step (c := 0) _
                        (all_last _ part25_795)
                        (all_last _ part25_1819))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_155)
                        (all_last _ part25_1179))
                      (all_step (c := 0) _
                        (all_last _ part25_667)
                        (all_last _ part25_1691)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_411)
                        (all_last _ part25_1435))
                      (all_step (c := 0) _
                        (all_last _ part25_923)
                        (all_last _ part25_1947)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_91)
                        (all_last _ part25_1115))
                      (all_step (c := 0) _
                        (all_last _ part25_603)
                        (all_last _ part25_1627)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_347)
                        (all_last _ part25_1371))
                      (all_step (c := 0) _
                        (all_last _ part25_859)
                        (all_last _ part25_1883))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_219)
                        (all_last _ part25_1243))
                      (all_step (c := 0) _
                        (all_last _ part25_731)
                        (all_last _ part25_1755)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_475)
                        (all_last _ part25_1499))
                      (all_step (c := 0) _
                        (all_last _ part25_987)
                        (all_last _ part25_2011))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_59)
                        (all_last _ part25_1083))
                      (all_step (c := 0) _
                        (all_last _ part25_571)
                        (all_last _ part25_1595)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_315)
                        (all_last _ part25_1339))
                      (all_step (c := 0) _
                        (all_last _ part25_827)
                        (all_last _ part25_1851))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_187)
                        (all_last _ part25_1211))
                      (all_step (c := 0) _
                        (all_last _ part25_699)
                        (all_last _ part25_1723)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_443)
                        (all_last _ part25_1467))
                      (all_step (c := 0) _
                        (all_last _ part25_955)
                        (all_last _ part25_1979)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_123)
                        (all_last _ part25_1147))
                      (all_step (c := 0) _
                        (all_last _ part25_635)
                        (all_last _ part25_1659)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_379)
                        (all_last _ part25_1403))
                      (all_step (c := 0) _
                        (all_last _ part25_891)
                        (all_last _ part25_1915))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_251)
                        (all_last _ part25_1275))
                      (all_step (c := 0) _
                        (all_last _ part25_763)
                        (all_last _ part25_1787)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_507)
                        (all_last _ part25_1531))
                      (all_step (c := 0) _
                        (all_last _ part25_1019)
                        (all_last _ part25_2043)))))))))
        (all_step (c := 7) _
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_7)
                        (all_last _ part25_1031))
                      (all_step (c := 0) _
                        (all_last _ part25_519)
                        (all_last _ part25_1543)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_263)
                        (all_last _ part25_1287))
                      (all_step (c := 0) _
                        (all_last _ part25_775)
                        (all_last _ part25_1799))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_135)
                        (all_last _ part25_1159))
                      (all_step (c := 0) _
                        (all_last _ part25_647)
                        (all_last _ part25_1671)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_391)
                        (all_last _ part25_1415))
                      (all_step (c := 0) _
                        (all_last _ part25_903)
                        (all_last _ part25_1927)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_71)
                        (all_last _ part25_1095))
                      (all_step (c := 0) _
                        (all_last _ part25_583)
                        (all_last _ part25_1607)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_327)
                        (all_last _ part25_1351))
                      (all_step (c := 0) _
                        (all_last _ part25_839)
                        (all_last _ part25_1863))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_199)
                        (all_last _ part25_1223))
                      (all_step (c := 0) _
                        (all_last _ part25_711)
                        (all_last _ part25_1735)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_455)
                        (all_last _ part25_1479))
                      (all_step (c := 0) _
                        (all_last _ part25_967)
                        (all_last _ part25_1991))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_39)
                        (all_last _ part25_1063))
                      (all_step (c := 0) _
                        (all_last _ part25_551)
                        (all_last _ part25_1575)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_295)
                        (all_last _ part25_1319))
                      (all_step (c := 0) _
                        (all_last _ part25_807)
                        (all_last _ part25_1831))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_167)
                        (all_last _ part25_1191))
                      (all_step (c := 0) _
                        (all_last _ part25_679)
                        (all_last _ part25_1703)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_423)
                        (all_last _ part25_1447))
                      (all_step (c := 0) _
                        (all_last _ part25_935)
                        (all_last _ part25_1959)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_103)
                        (all_last _ part25_1127))
                      (all_step (c := 0) _
                        (all_last _ part25_615)
                        (all_last _ part25_1639)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_359)
                        (all_last _ part25_1383))
                      (all_step (c := 0) _
                        (all_last _ part25_871)
                        (all_last _ part25_1895))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_231)
                        (all_last _ part25_1255))
                      (all_step (c := 0) _
                        (all_last _ part25_743)
                        (all_last _ part25_1767)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_487)
                        (all_last _ part25_1511))
                      (all_step (c := 0) _
                        (all_last _ part25_999)
                        (all_last _ part25_2023)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_23)
                        (all_last _ part25_1047))
                      (all_step (c := 0) _
                        (all_last _ part25_535)
                        (all_last _ part25_1559)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_279)
                        (all_last _ part25_1303))
                      (all_step (c := 0) _
                        (all_last _ part25_791)
                        (all_last _ part25_1815))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_151)
                        (all_last _ part25_1175))
                      (all_step (c := 0) _
                        (all_last _ part25_663)
                        (all_last _ part25_1687)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_407)
                        (all_last _ part25_1431))
                      (all_step (c := 0) _
                        (all_last _ part25_919)
                        (all_last _ part25_1943)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_87)
                        (all_last _ part25_1111))
                      (all_step (c := 0) _
                        (all_last _ part25_599)
                        (all_last _ part25_1623)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_343)
                        (all_last _ part25_1367))
                      (all_step (c := 0) _
                        (all_last _ part25_855)
                        (all_last _ part25_1879))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_215)
                        (all_last _ part25_1239))
                      (all_step (c := 0) _
                        (all_last _ part25_727)
                        (all_last _ part25_1751)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_471)
                        (all_last _ part25_1495))
                      (all_step (c := 0) _
                        (all_last _ part25_983)
                        (all_last _ part25_2007))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_55)
                        (all_last _ part25_1079))
                      (all_step (c := 0) _
                        (all_last _ part25_567)
                        (all_last _ part25_1591)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_311)
                        (all_last _ part25_1335))
                      (all_step (c := 0) _
                        (all_last _ part25_823)
                        (all_last _ part25_1847))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_183)
                        (all_last _ part25_1207))
                      (all_step (c := 0) _
                        (all_last _ part25_695)
                        (all_last _ part25_1719)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_439)
                        (all_last _ part25_1463))
                      (all_step (c := 0) _
                        (all_last _ part25_951)
                        (all_last _ part25_1975)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_119)
                        (all_last _ part25_1143))
                      (all_step (c := 0) _
                        (all_last _ part25_631)
                        (all_last _ part25_1655)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_375)
                        (all_last _ part25_1399))
                      (all_step (c := 0) _
                        (all_last _ part25_887)
                        (all_last _ part25_1911))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_247)
                        (all_last _ part25_1271))
                      (all_step (c := 0) _
                        (all_last _ part25_759)
                        (all_last _ part25_1783)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_503)
                        (all_last _ part25_1527))
                      (all_step (c := 0) _
                        (all_last _ part25_1015)
                        (all_last _ part25_2039))))))))
          (all_step (c := 6) _
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_15)
                        (all_last _ part25_1039))
                      (all_step (c := 0) _
                        (all_last _ part25_527)
                        (all_last _ part25_1551)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_271)
                        (all_last _ part25_1295))
                      (all_step (c := 0) _
                        (all_last _ part25_783)
                        (all_last _ part25_1807))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_143)
                        (all_last _ part25_1167))
                      (all_step (c := 0) _
                        (all_last _ part25_655)
                        (all_last _ part25_1679)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_399)
                        (all_last _ part25_1423))
                      (all_step (c := 0) _
                        (all_last _ part25_911)
                        (all_last _ part25_1935)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_79)
                        (all_last _ part25_1103))
                      (all_step (c := 0) _
                        (all_last _ part25_591)
                        (all_last _ part25_1615)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_335)
                        (all_last _ part25_1359))
                      (all_step (c := 0) _
                        (all_last _ part25_847)
                        (all_last _ part25_1871))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_207)
                        (all_last _ part25_1231))
                      (all_step (c := 0) _
                        (all_last _ part25_719)
                        (all_last _ part25_1743)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_463)
                        (all_last _ part25_1487))
                      (all_step (c := 0) _
                        (all_last _ part25_975)
                        (all_last _ part25_1999))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_47)
                        (all_last _ part25_1071))
                      (all_step (c := 0) _
                        (all_last _ part25_559)
                        (all_last _ part25_1583)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_303)
                        (all_last _ part25_1327))
                      (all_step (c := 0) _
                        (all_last _ part25_815)
                        (all_last _ part25_1839))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_175)
                        (all_last _ part25_1199))
                      (all_step (c := 0) _
                        (all_last _ part25_687)
                        (all_last _ part25_1711)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_431)
                        (all_last _ part25_1455))
                      (all_step (c := 0) _
                        (all_last _ part25_943)
                        (all_last _ part25_1967)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_111)
                        (all_last _ part25_1135))
                      (all_step (c := 0) _
                        (all_last _ part25_623)
                        (all_last _ part25_1647)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_367)
                        (all_last _ part25_1391))
                      (all_step (c := 0) _
                        (all_last _ part25_879)
                        (all_last _ part25_1903))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_239)
                        (all_last _ part25_1263))
                      (all_step (c := 0) _
                        (all_last _ part25_751)
                        (all_last _ part25_1775)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_495)
                        (all_last _ part25_1519))
                      (all_step (c := 0) _
                        (all_last _ part25_1007)
                        (all_last _ part25_2031)))))))
            (all_step (c := 5) _
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_31)
                        (all_last _ part25_1055))
                      (all_step (c := 0) _
                        (all_last _ part25_543)
                        (all_last _ part25_1567)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_287)
                        (all_last _ part25_1311))
                      (all_step (c := 0) _
                        (all_last _ part25_799)
                        (all_last _ part25_1823))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_159)
                        (all_last _ part25_1183))
                      (all_step (c := 0) _
                        (all_last _ part25_671)
                        (all_last _ part25_1695)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_415)
                        (all_last _ part25_1439))
                      (all_step (c := 0) _
                        (all_last _ part25_927)
                        (all_last _ part25_1951)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_95)
                        (all_last _ part25_1119))
                      (all_step (c := 0) _
                        (all_last _ part25_607)
                        (all_last _ part25_1631)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_351)
                        (all_last _ part25_1375))
                      (all_step (c := 0) _
                        (all_last _ part25_863)
                        (all_last _ part25_1887))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_223)
                        (all_last _ part25_1247))
                      (all_step (c := 0) _
                        (all_last _ part25_735)
                        (all_last _ part25_1759)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_479)
                        (all_last _ part25_1503))
                      (all_step (c := 0) _
                        (all_last _ part25_991)
                        (all_last _ part25_2015))))))
              (all_step (c := 4) _
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_63)
                        (all_last _ part25_1087))
                      (all_step (c := 0) _
                        (all_last _ part25_575)
                        (all_last _ part25_1599)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_319)
                        (all_last _ part25_1343))
                      (all_step (c := 0) _
                        (all_last _ part25_831)
                        (all_last _ part25_1855))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_191)
                        (all_last _ part25_1215))
                      (all_step (c := 0) _
                        (all_last _ part25_703)
                        (all_last _ part25_1727)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_447)
                        (all_last _ part25_1471))
                      (all_step (c := 0) _
                        (all_last _ part25_959)
                        (all_last _ part25_1983)))))
                (all_step (c := 3) _
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_127)
                        (all_last _ part25_1151))
                      (all_step (c := 0) _
                        (all_last _ part25_639)
                        (all_last _ part25_1663)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_383)
                        (all_last _ part25_1407))
                      (all_step (c := 0) _
                        (all_last _ part25_895)
                        (all_last _ part25_1919))))
                  (all_step (c := 2) _
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_255)
                        (all_last _ part25_1279))
                      (all_step (c := 0) _
                        (all_last _ part25_767)
                        (all_last _ part25_1791)))
                    (all_step (c := 1) _
                      (all_step (c := 0) _
                        (all_last _ part25_511)
                        (all_last _ part25_1535))
                      (all_step (c := 0) _
                        (all_last _ part25_1023)
                        (all_last _ part25_2047))))))))))))

theorem groupRoot25 : Enclosed 25 19523121687502535549260316519 262144 :=
  of_blocks (k := 14) (c := 11) (V := grid25.Y) (R := grid25.J) scalar25 blocks25

end
end Theory.KitaevCut.CutBits
