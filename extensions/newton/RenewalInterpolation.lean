import RenewalLinear

/-!
# The two endpoint estimates imply the interior estimates

Only the upper radius needs existence of solutions. The lower estimates
on the derivative bound every solution at both radii. Interpolation
first handles finite data and finite sets of output lengths. Taking a
subsequence gives a solution for the original, untruncated datum.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Newton
open Filter Topology Finset
noncomputable section

/-- An a priori estimate for the linearized equation. -/
def Lower (e r M : ℝ) (V : Series) : Prop :=
  ∀ (c : ℝ) (u : Series), Step u → Weighted r u →
    AtMost r c (derivG e V u) → AtMost r (M*c) u

variable {e M N r : ℝ} {V h : Series} {U : ℕ → Series}

theorem lower_combo (hr : r ∈ Set.Icc (1.0125:ℝ) 1.01325) (hl : Lower e r M V)
    (hstep : ∀ k, Step (U k)) (hw : ∀ k, Weighted 1.01325 (U k))
    (he : ∀ k, single k h + derivG e V (U k) = 0) (S : Finset ℕ) :
    CircleBound S h U r M := by
  intro c
  obtain ⟨hp,hb,heq⟩ := solve_combo hstep hw he S c
  apply hl _ _ hp (hb.restrict (by linarith [hr.1]) hr.2)
  rw [eq_neg_of_add_eq_zero_right heq]
  exact (combo_input S h r c).neg

theorem finite_tendsto (h : Series) :
    Tendsto (fun j => combination (range j) (fun k => single k h) (fun _ => 1))
      atTop (𝓝 h) := by
  refine tendsto_pi_nhds.mpr fun w => ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop w.length] with j hj
  simp [combo_single_apply, hj]

theorem interpolate (hm : 0 ≤ M) (hn : 0 ≤ N) (hmn : 2*N ≤ M)
    (hv : Weighted 1.01325 V) (hs : SolvesAt e 1.01325 N V)
    (ha : Lower e 1.0125 M V) (hb : Lower e 1.01325 N V) (j : ℕ) :
    SolvesAt e (radius (j+1)) (M * factor j) V := by
  intro c h ho hc
  have aux (k : ℕ) : ∃ u, Step u ∧ Weighted 1.01325 u ∧ single k h + derivG e V u = 0 := by
    obtain ⟨b,hb⟩ := (single_weighted 1.01325 k h).bounded
    obtain ⟨u,hu,bu,eq⟩ := hs b _ (single_odd ho k) hb
    exact ⟨u, hu, bu.weighted, eq⟩
  choose U hstep hw he using aux
  let F := fun i => combination (range i) U (fun _ => 1)
  have bound (i : ℕ) : AtMost (radius (j+1)) (M*factor j*c) (F i) := by
    have h1 := lower_combo (by norm_num) ha hstep hw he (range i)
    have h2 := lower_combo (by norm_num) hb hstep hw he (range i)
    exact combo_bound ⟨(radius_gt _).le, radius_top _⟩ hm hn hmn hc h1 h2 j rfl
  obtain ⟨u,φ,hφ,hu,_⟩ := compact_subseq (radius_one (j+1)) (fun i => (bound i).within)
  have eq := fun i => solve_combo hstep hw he (range i) (fun _ => 1)
  refine ⟨u, Step.closed hu (fun i => (eq (φ i)).1), AtMost.closed hu (fun i => bound (φ i)), ?_⟩
  obtain ⟨_,bv⟩ := (hv.restrict (radius_pos _) (radius_top (j+1))).bounded
  have ht := derivG_limit e (radius_one _) bv (fun i => bound (φ i)) hu
  have hg := ((finite_tendsto h).comp hφ.tendsto_atTop).add ht
  apply tendsto_nhds_unique hg
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun i => (eq (φ i)).2.2.symm

end
end Theory.KitaevCut.Renewal.Newton
