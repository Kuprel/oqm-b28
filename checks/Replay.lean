import Lean.CoreM
import Lean.Replay

/-!
# Recheck the project declarations in a fresh Mathlib environment

Run `lake env lean --run checks/Replay.lean` from the project root after
`lake build`. This is a separate kernel pass using Lean's replay API.
The default and extension runs start from Mathlib. The single-module
mode starts from that module's direct imports.
Use `--extension` after `lake build Kitaev.Cut.Transitions Kitaev.Modulus Kitaev.Gap.FiniteWindow`
to check the new estimates together with their B28 dependencies.
To replay a generated module, put its output folder on LEAN_PATH and
pass `--module SharpGap`, for example.
-/

open Lean

def main (args : List String) : IO Unit := do
  let extensionOnly := args == ["--extension"]
  let selected := match args with
    | ["--module", name] => some name.toName
    | _ => none
  unless args.isEmpty || extensionOnly || selected.isSome do
    throw <| IO.userError "Usage: lean --run checks/Replay.lean [--extension | --module NAME]"
  initSearchPath (← findSysroot)
  let mut baseImports : Array Import := #[{module := `Mathlib}]
  let mut modules := if let some m := selected then #[m] else if extensionOnly then
    #[`Kitaev.Cut.Transitions, `Kitaev.Modulus, `Kitaev.Gap.FiniteWindow]
  else #[`Kitaev]
  if args.isEmpty then
    for path in ← System.FilePath.walkDir "Kitaev" do
      if path.extension != some "lean" then continue
      modules := modules.push (← moduleNameOfFileName path none)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut input : Nat := 0
  let mut skipped : Nat := 0
  let mut i := 0
  while i < modules.size do
    let m := modules[i]!
    i := i + 1
    let file ← findOLean m
    let (data, _) ← readModuleData file
    if selected.isSome then baseImports := data.imports
    if extensionOnly then
      for dep in data.imports do
        if (`Kitaev).isPrefixOf dep.module && !modules.contains dep.module then
          modules := modules.push dep.module
    if data.isModule then throw <| IO.userError s!"Unexpected multi-part module {m}"
    for name in data.constNames, ci in data.constants do
      input := input + 1
      if ci.isAxiom then throw <| IO.userError s!"Project axiom {name}"
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        IO.println s!"Outside kernel replay (unsafe or partial): {name}"
      if let some old := constants[name]? then
        -- Two modules may generate the same auxiliary lemma. One proof of it suffices.
        let (.thmInfo _, .thmInfo _) := (old, ci)
          | throw <| IO.userError s!"Duplicate project constant {name}"
        unless old.type == ci.type && old.levelParams == ci.levelParams do
          throw <| IO.userError s!"Duplicate project constant {name}"
        IO.println s!"Generated in two modules: {name}"
        continue
      constants := constants.insert name ci
  IO.println s!"Read {input} declarations from {modules.size} project modules."
  IO.println s!"Distinct constants {constants.size}. Unsafe or partial entries {skipped}."
  let base ← importModules baseImports {} (trustLevel := 0)
  let extensionNames := #[
    `Theory.KitaevLimit.density_sqrt_compare, `Theory.KitaevLimit.density_reciprocal,
    `Theory.KitaevLimit.density_at_zero, `Theory.KitaevLimit.density_upper,
    `Theory.KitaevLimit.density_between_zeros,
    `Theory.KitaevLimit.density_sum_between_zeros,
    `Theory.KitaevLimit.density_return,
    `Theory.KitaevLimit.zero_margin,
    `Theory.KitaevCut.signed_strictMono, `Theory.KitaevCut.crossing_bound,
    `Theory.KitaevCut.density_zero_cubic, `Theory.KitaevCut.target_4699,
    `Theory.KitaevCut.density_zero_of_cofinal_sign, `Theory.KitaevCut.density_zero_of_no_roots,
    `Theory.KitaevCut.short_lower,
    `Theory.KitaevCut.firstRoot_least,
    `Theory.KitaevCut.firstRoot_strictAnti,
    `Theory.KitaevCut.firstRoot_tendsto,
    `Theory.KitaevCut.density_zero_root_interval,
    `Theory.KitaevCut.le_rootLimit_iff,
    `Theory.KitaevCut.le_rootLimit_of_square,
    `Theory.KitaevCut.first_zero_le_root_endpoint,
    `Theory.KitaevCut.eventually_singular,
    `Theory.KitaevCut.Join.Test.double,
    `Theory.KitaevCut.Join.Test.lower,
    `Theory.KitaevCut.cut_attained,
    `Theory.KitaevCut.density_of_test,
    `Theory.KitaevCut.positive_of_signed,
    `Theory.KitaevCut.positive_of_singular,
    `Theory.KitaevCut.zero_iff_negative,
    `Theory.KitaevCut.root_energy,
    `Theory.KitaevCut.bulk_zero_of_roots,
    `Theory.KitaevCut.lastRoot_greatest,
    `Theory.KitaevCut.lastRoot_strictAnti,
    `Theory.KitaevCut.lastRoot_tendsto,
    `Theory.KitaevCut.first_zero_from_roots,
    `Theory.KitaevCut.target_iff,
    `Theory.KitaevCut.transition_of_roots,
    `Theory.KitaevCut.transition_iff,
    `Theory.KitaevCut.maximal_zero_interval,
    `Theory.KitaevCut.single_iff_limits,
    `Theory.KitaevCut.single_iff_width,
    `Theory.KitaevCut.third_root,
    `Theory.KitaevCut.single_of_at_most_two,
    `Theory.KitaevCut.single_iff_separation,
    `Theory.KitaevCut.target_iff_roots,
    `Theory.KitaevCut.single_of_two_in_window,
    `Theory.KitaevGap.Ring.dd_weighted,
    `Theory.KitaevGap.Ring.transfer_of_dd,
    `Theory.KitaevGap.Ring.window_of_transfer,
    `Theory.KitaevGap.Ring.cnt_blocked,
    `Theory.KitaevGap.Ring.cnt_pair,
    `Theory.KitaevGap.Ring.runTransfer16,
    `Theory.KitaevGap.Ring.weighted_single,
    `Theory.KitaevGap.Ring.norm_energy,
    `Theory.KitaevGap.Ring.dd_noise,
    `Theory.KitaevGap.Ring.noise_uniform,
    `Theory.KitaevGap.Ring.transfer_noise,
    `Theory.KitaevGap.Ring.count_interpolate,
    `Theory.KitaevGap.Ring.GapWindow.interior,
    `Theory.KitaevGap.Ring.GapWindow.gap,
    `Theory.KitaevGap.Ring.windows]
  let required : Array Name := if selected.isSome then #[] else if extensionOnly then extensionNames else extensionNames ++ #[
    `Theory.KitaevLimit.ground_limit, `Theory.KitaevLimit.least_zero,
    `Theory.KitaevPauli.spinSum_eq, `Theory.KitaevPauli.spinH_pauli,
    `Theory.KitaevPauli.periodic_eq, `Theory.KitaevPauli.spin_error,
    `Theory.KitaevPauli.spinGround_iff, `Theory.KitaevPauli.restored_iff,
    `Theory.KitaevCheck.gram_lower_of_error, `Theory.KitaevSpin.of_tests,
    `Theory.KitaevSpin.DensityBound.join, `Theory.KitaevSpin.start,
    `Theory.KitaevSpin.DensityBound.least, `Theory.KitaevSpin.DensityBound.pauli_limit,
    `Theory.KitaevSpin.pauli_estimates, `Theory.KitaevPauli.density_margin,
    `Theory.KitaevCut.density_zero, `Theory.KitaevCut.Cert.sound, `Theory.KitaevCut.NodeW.of,
    `Theory.KitaevCut.NodeW.between, `Theory.KitaevCut.NodeN.of, `Theory.KitaevCut.NodeN.between,
    `Theory.KitaevCut.level_step, `Theory.KitaevCut.chain_lower,
    `Theory.KitaevStrict.Pair.directed_gap, `Theory.KitaevStrict.JW.reference,
    `Theory.KitaevGap.Ring.half_doublet, `Theory.KitaevGap.LCert.RawW.Good.between,
    `Theory.KitaevGap.LCert.RawN.Good.between, `Theory.KitaevGap.level_step,
    `Theory.KitaevGap.chain_lower, `Theory.KitaevGap.Ring.chainLow_of,
    `Theory.KitaevGap.Raw.RawR.Good.low, `Theory.KitaevGap.Raw.RawI.Good.low,
    `Theory.KitaevGap.Ring.transfer, `Theory.KitaevGap.Ring.separated_of_window,
    `Theory.KitaevPauli.remove_cutoff, `Theory.KitaevGap.Ring.window,
    `Theory.KitaevGap.Ring.gap_of_window, `Theory.KitaevPauli.Ring.no_kernel,
    `Theory.KitaevPauli.finite_doublet, `Theory.KitaevPauli.endpoint_doublet,
    `Theory.KitaevPauli.doublet_all, `Theory.KitaevStrict.GroundDoublet.eigenvalue_gap,
    `Theory.KitaevStrict.GroundDoublet.of_eigenvalues, `Theory.KitaevPauli.Ring.rotation_ground,
    `Theory.Goldstone.orthogonal, `Theory.Goldstone.gap_bound,
    `Theory.KitaevPauli.periodic_gap_bound, `Theory.KitaevPauli.excitation_below,
    `Theory.KitaevPauli.scaled_gapless, `Theory.KitaevPauli.gapless,
    `Theory.KitaevPauli.restored_of_gap, `Theory.KitaevPauli.restored_of_scaled_gap,
    `Theory.KitaevPauli.energy_of_gap]
  for name in required do
    let some (.thmInfo _) := constants[name]?
      | throw <| IO.userError s!"Missing input theorem {name}"
    if (base.toKernelEnv.find? name).isSome then
      throw <| IO.userError s!"Unexpected pre-existing theorem {name}"
  (← IO.getStdout).flush
  let kernel ← base.toKernelEnv.replay constants
  let mut checked := 0
  for (name, ci) in constants.toList do
    if ci.isUnsafe || ci.isPartial then continue
    let some added := kernel.find? name
      | throw <| IO.userError s!"Missing replayed declaration {name}"
    if added.type != ci.type then throw <| IO.userError s!"Mismatched type for {name}"
    checked := checked + 1
  IO.println s!"Verified {checked} declaration types in the replayed kernel environment."
  for name in required do
    let some (.thmInfo _) := kernel.find? name | throw <| IO.userError s!"Missing theorem {name}"
    IO.println s!"Kernel replay verified {name}"
  if let some m := selected then
    IO.println s!"Kernel replay of {m} complete."
  else if extensionOnly then
    IO.println "Kernel replay of the extension and its B28 dependencies complete."
  else
    IO.println "Project kernel replay complete."
