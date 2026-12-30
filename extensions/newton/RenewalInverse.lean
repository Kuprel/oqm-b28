import RenewalTaylor

/-!
# A bounded right inverse after changing the center

Use successive corrections at the original center. Each solve contracts
the residual by K M, where K bounds the change of derivative and M
bounds the initial right inverse. Coordinatewise closedness supplies an
exact solve, including for the unbounded part of the charge.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Filter Topology
noncomputable section

/-- A bound for solving the linear equation on odd data. -/
def SolvesAt (e r M : ℝ) (W : Series) : Prop :=
  ∀ (c : ℝ) (h : Series), grade h = -h → AtMost r c h →
    ∃ u, Step u ∧ AtMost r (M*c) u ∧ h + derivG e W u = 0

/-- A bound for the difference of two linearizations. -/
def DeltaAt (e r K : ℝ) (V W : Series) : Prop :=
  ∀ (x : ℝ) (u : Series), Step u → AtMost r x u →
    AtMost r (K*x) (derivG e W u - derivG e V u)

variable {e r M K c L : ℝ} {W V h : Series}

private theorem finite_solve (hr : 1 < r)
    (hw : grade W = W) (hs : SolvesAt e r M V) (hd : DeltaAt e r K V W)
    (hh : grade h = -h) (hb : AtMost r c h) (hl : L * (1-K*M) = M) (j : ℕ) :
    ∃ u, Step u ∧ AtMost r (L*c*(1-(K*M)^j)) u ∧
      AtMost r ((K*M)^j*c) (h + derivG e W u) := by
  have hr0 : 0 ≤ r := by linarith
  induction j with
  | zero =>
    refine ⟨0, Step.zero, AtMost.zero r (by simp), ?_⟩
    simpa only [pow_zero, one_mul, derivG_zero, add_zero] using hb
  | succ j ih =>
    obtain ⟨u, hu, bu, res⟩ := ih
    have ho : grade (h + derivG e W u) = -(h + derivG e W u) := by
      rw [grade_add, hh, derivG_odd e hw hu, neg_add]
    obtain ⟨v, hv, bv, heq⟩ := hs _ _ ho res
    refine ⟨u+v, hu.add hv, ?_, ?_⟩
    · apply (bu.add bv hr0).enlarge
      rw [pow_succ]
      have he := congrArg (fun a => a * (K*M)^j * c) hl
      linarith
    · have he : h + derivG e W (u+v) = derivG e W v - derivG e V v := by
        rw [derivG_add e W (bu.weighted.decay hr) (bv.weighted.decay hr)]
        rw [← add_assoc, eq_neg_of_add_eq_zero_left heq]
        abel
      rw [he]
      apply (hd _ _ hv bv).enlarge
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem SolvesAt.perturb (hs : SolvesAt e r M V) (hr : 1 < r) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (hw : grade W = W) (bw : AtMost r c W) (hd : DeltaAt e r K V W) (hq : K*M < 1) :
    SolvesAt e r (M / (1-K*M)) W := by
  intro b h hh hb
  let L := M / (1-K*M)
  have hl : L * (1-K*M) = M := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
  have hl0 : 0 ≤ L := div_nonneg hm (sub_pos.mpr hq).le
  choose U hp hU hG using finite_solve hr hw hs hd hh hb hl
  have bound (j : ℕ) : AtMost r (L*b) (U j) :=
    (hU j).enlarge (mul_le_of_le_one_right (mul_nonneg hl0 hb.nonneg)
      (sub_le_self _ (pow_nonneg (mul_nonneg hk hm) _)))
  obtain ⟨u,φ,hφ,hu,_⟩ := compact_subseq hr (fun j => (bound j).within)
  have hz : Tendsto (fun j => h + derivG e W (U j)) atTop (𝓝 0) := by
    apply AtMost.small hr hG (fun _ => le_rfl)
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hk hm) hq).mul_const b
  refine ⟨u, Step.closed hu (fun j => hp (φ j)), AtMost.closed hu (fun j => bound (φ j)), ?_⟩
  have he : Tendsto (fun j => h + derivG e W (U (φ j))) atTop (𝓝 (h + derivG e W u)) :=
    tendsto_const_nhds.add (derivG_limit e hr bw (fun j => bound (φ j)) hu)
  exact tendsto_nhds_unique he (hz.comp hφ.tendsto_atTop)

theorem DeltaAt.refl (e r : ℝ) (V : Series) : DeltaAt e r 0 V V := by
  intro x u _ _
  rw [sub_self, show (0 : ℝ) * x = 0 by simp]
  exact AtMost.zero _ le_rfl

theorem DeltaAt.trans {U : Series} (hd : DeltaAt e r K V W) (hg : DeltaAt e r L W U)
    (hr : 0 ≤ r) : DeltaAt e r (K+L) V U := by
  intro x v hv bv
  rw [show derivG e U v - derivG e V v =
    (derivG e W v - derivG e V v) + (derivG e U v - derivG e W v) by abel, _root_.add_mul]
  exact (hd _ _ hv bv).add (hg _ _ hv bv) hr

theorem DeltaAt.enlarge (hd : DeltaAt e r K V W) (h : K ≤ L) : DeltaAt e r L V W := by
  intro x u hu bu
  exact (hd _ _ hu bu).enlarge (mul_le_mul_of_nonneg_right h bu.nonneg)

end
end Theory.KitaevCut.Renewal
