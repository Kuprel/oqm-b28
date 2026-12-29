import Kitaev

/-!
# Axioms of the root library

Run `lake env lean checks/Audit.lean` after `lake build`. The two examples check
the statements written out in full. The last command examines every declaration
of the library and prints the axiom sets of the main results.
-/

set_option autoImplicit false

open Theory Theory.KitaevStrict Filter Set
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Any choice of ground energies, at the right end of the certified interval.
example (E : ℕ → ℝ) (hE : ∀ n, KitaevPauli.sumGround (n+3) 0.4584 (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1/10^55 < e :=
  KitaevSpin.start.pauli_limit (by norm_num) ⟨by norm_num, le_rfl⟩ hE

-- The gap at 1/2 with its constants.
example {N : ℕ} [NeZero N] (hn : 512 < N) : (1/60:ℝ) • (1 - JW.P N) ≤ JW.H N 0 :=
  JW.reference hn

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut modules : NameSet := {}
  let mut count : Nat := 0
  let mut names : Array Name := #[]
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`Kitaev).isPrefixOf mod.module do continue
    modules := modules.insert mod.module
    count := count + 1
    for name in data.constNames, decl in data.constants do
      if decl.isAxiom then throwError "New axiom {name}"
      names := names.push name
  for path in ← _root_.System.FilePath.walkDir "Kitaev" do
    if path.extension != some "lean" then continue
    unless modules.contains (← moduleNameOfFileName path none) do
      throwError "Missing import for {path}"
  if names.isEmpty then throwError "Missing Kitaev proofs"
  -- Lean 4.38 can share the dependency traversal across declarations.
  -- This API loads the private proof bodies of all imported modules.
  let results ← CollectAxioms.handleRequest {
    imports := #[{module := `Kitaev}]
    searchPath := (← searchPathRef.get).toArray
    consts := names
  } {}
  unless results.size == names.size do throwError "Incomplete axiom report"
  let mut checked : NameMap (Array Name) := {}
  for name in names, axioms in results do
    checked := checked.insert name axioms
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  -- Reuse the checked sets so that printing a theorem never reloads its imports.
  let report : Array Name := #[
    -- The limit of the energy per site, and the spin chain.
    ``Theory.KitaevLimit.ground_limit,
    ``Theory.KitaevLimit.least_zero,
    ``Theory.KitaevLimit.density_sqrt_compare,
    ``Theory.KitaevLimit.density_reciprocal,
    ``Theory.KitaevLimit.density_at_zero,
    ``Theory.KitaevLimit.density_upper,
    ``Theory.KitaevLimit.density_between_zeros,
    ``Theory.KitaevLimit.density_sum_between_zeros,
    ``Theory.KitaevLimit.density_return,
    ``Theory.KitaevLimit.zero_margin,
    ``Theory.KitaevPauli.spinSum_eq,
    ``Theory.KitaevPauli.spinH_pauli,
    ``Theory.KitaevPauli.periodic_eq,
    ``Theory.KitaevPauli.spin_error,
    ``Theory.KitaevPauli.spinGround_iff,
    ``Theory.KitaevPauli.restored_iff,
    -- Positive density from finite matrix inequalities. `checks/spin` supplies further data.
    ``Theory.KitaevCheck.gram_lower_of_error,
    ``Theory.KitaevSpin.of_tests,
    ``Theory.KitaevSpin.DensityBound.join,
    ``Theory.KitaevSpin.start,
    ``Theory.KitaevSpin.DensityBound.least,
    ``Theory.KitaevSpin.DensityBound.pauli_limit,
    ``Theory.KitaevSpin.pauli_estimates,
    ``Theory.KitaevPauli.density_margin,
    -- Zero density from finite certificates and tables. `checks/cut` supplies the data.
    ``Theory.KitaevCut.density_zero,
    ``Theory.KitaevCut.signed_strictMono,
    ``Theory.KitaevCut.crossing_bound,
    ``Theory.KitaevCut.density_zero_cubic,
    ``Theory.KitaevCut.target_4699,
    ``Theory.KitaevCut.density_zero_of_cofinal_sign,
    ``Theory.KitaevCut.density_zero_of_no_roots,
    ``Theory.KitaevCut.short_lower,
    ``Theory.KitaevCut.firstRoot_least,
    ``Theory.KitaevCut.firstRoot_strictAnti,
    ``Theory.KitaevCut.firstRoot_tendsto,
    ``Theory.KitaevCut.density_zero_root_interval,
    ``Theory.KitaevCut.le_rootLimit_iff,
    ``Theory.KitaevCut.le_rootLimit_of_square,
    ``Theory.KitaevCut.first_zero_le_root_endpoint,
    ``Theory.KitaevCut.eventually_singular,
    ``Theory.KitaevCut.Join.Test.double,
    ``Theory.KitaevCut.Join.Test.lower,
    ``Theory.KitaevCut.cut_attained,
    ``Theory.KitaevCut.density_of_test,
    ``Theory.KitaevCut.positive_of_signed,
    ``Theory.KitaevCut.positive_of_singular,
    ``Theory.KitaevCut.zero_iff_negative,
    ``Theory.KitaevCut.root_energy,
    ``Theory.KitaevCut.bulk_zero_of_roots,
    ``Theory.KitaevCut.lastRoot_greatest,
    ``Theory.KitaevCut.lastRoot_strictAnti,
    ``Theory.KitaevCut.lastRoot_tendsto,
    ``Theory.KitaevCut.first_zero_from_roots,
    ``Theory.KitaevCut.target_iff,
    ``Theory.KitaevCut.transition_of_roots,
    ``Theory.KitaevCut.transition_iff,
    ``Theory.KitaevCut.maximal_zero_interval,
    ``Theory.KitaevCut.single_iff_limits,
    ``Theory.KitaevCut.single_iff_width,
    ``Theory.KitaevCut.third_root,
    ``Theory.KitaevCut.single_of_at_most_two,
    ``Theory.KitaevCut.single_iff_separation,
    ``Theory.KitaevCut.target_iff_roots,
    ``Theory.KitaevCut.single_of_two_in_window,
    ``Theory.KitaevCut.Cert.sound,
    ``Theory.KitaevCut.NodeW.of,
    ``Theory.KitaevCut.NodeW.between,
    ``Theory.KitaevCut.NodeN.of,
    ``Theory.KitaevCut.NodeN.between,
    ``Theory.KitaevCut.level_step,
    ``Theory.KitaevCut.chain_lower,
    -- The uniform gap from finite certificates and tables. `checks/gap` supplies the data.
    ``Theory.KitaevStrict.Pair.directed_gap,
    ``Theory.KitaevStrict.JW.reference,
    ``Theory.KitaevGap.Ring.half_doublet,
    ``Theory.KitaevGap.LCert.RawW.Good.between,
    ``Theory.KitaevGap.LCert.RawN.Good.between,
    ``Theory.KitaevGap.level_step,
    ``Theory.KitaevGap.chain_lower,
    ``Theory.KitaevGap.Ring.chainLow_of,
    ``Theory.KitaevGap.Raw.RawR.Good.low,
    ``Theory.KitaevGap.Raw.RawI.Good.low,
    ``Theory.KitaevGap.Ring.transfer,
    ``Theory.KitaevGap.Ring.separated_of_window,
    ``Theory.KitaevPauli.remove_cutoff,
    ``Theory.KitaevGap.Ring.window,
    ``Theory.KitaevGap.Ring.gap_of_window,
    ``Theory.KitaevGap.Ring.dd_weighted,
    ``Theory.KitaevGap.Ring.transfer_of_dd,
    ``Theory.KitaevGap.Ring.window_of_transfer,
    ``Theory.KitaevGap.Ring.cnt_blocked,
    ``Theory.KitaevGap.Ring.cnt_pair,
    ``Theory.KitaevGap.Ring.runTransfer16,
    ``Theory.KitaevGap.Ring.weighted_single,
    ``Theory.KitaevGap.Ring.norm_energy,
    ``Theory.KitaevGap.Ring.dd_noise,
    ``Theory.KitaevGap.Ring.noise_uniform,
    ``Theory.KitaevGap.Ring.transfer_noise,
    ``Theory.KitaevGap.Ring.count_interpolate,
    ``Theory.KitaevGap.Ring.GapWindow.interior,
    ``Theory.KitaevGap.Ring.GapWindow.gap,
    ``Theory.KitaevGap.Ring.windows,
    -- Two ground states, no gap where the density is positive, and an exponentially small energy.
    ``Theory.KitaevPauli.Ring.no_kernel,
    ``Theory.KitaevPauli.finite_doublet,
    ``Theory.KitaevPauli.endpoint_doublet,
    ``Theory.KitaevPauli.doublet_all,
    ``Theory.KitaevStrict.GroundDoublet.eigenvalue_gap,
    ``Theory.KitaevStrict.GroundDoublet.of_eigenvalues,
    ``Theory.KitaevPauli.Ring.rotation_ground,
    ``Theory.Goldstone.orthogonal,
    ``Theory.Goldstone.gap_bound,
    ``Theory.KitaevPauli.periodic_gap_bound,
    ``Theory.KitaevPauli.excitation_below,
    ``Theory.KitaevPauli.scaled_gapless,
    ``Theory.KitaevPauli.gapless,
    ``Theory.KitaevPauli.restored_of_gap,
    ``Theory.KitaevPauli.restored_of_scaled_gap,
    ``Theory.KitaevPauli.energy_of_gap]
  for name in report do
    let some axioms := checked.find? name | throwError "Missing project declaration {name}"
    logInfo m!"'{name}' depends on axioms: {axioms}"
  logInfo m!"Audited {names.size} declarations in {count} Kitaev modules"
