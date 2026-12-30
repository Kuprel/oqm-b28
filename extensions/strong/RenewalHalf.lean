import RenewalTransferData

/-!
# A sharper use of three lines

The Newton scheme evaluates the inverse strictly below the top radius
after its first step. In fact these radii use only the lower half of the
interval. On this half the power bound for endpoint ratio 9/16 is below
the same affine majorant as before, with endpoint value 3/4 at the midpoint.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Newton
open Set Complex.HadamardThreeLines
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {a b r : ℝ}

theorem chord {L U t x : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ U) (hq : 16*U ≤ 9*L)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hx1 : x ≤ 1/2) (hxt : x ≤ t) :
    L^(1-t) * U^t ≤ L*(1-x/2) := by
  let q : ℝ := 3/4
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q ≤ 1 := by norm_num [q]
  have hmg := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ 1-2*x by linarith) (show 0 ≤ 2*x by linarith)
    (show 0 ≤ (1:ℝ) by norm_num) hq0.le (by ring)
  rw [Real.one_rpow, one_mul] at hmg
  have hcap : U ≤ L * q^2 := by unfold q; linarith
  calc
    _ ≤ L^(1-t) * (L * q^2)^t := by gcongr
    _ = L * q^(2*t) := by
      rw [Real.mul_rpow hl (sq_nonneg _), ← mul_assoc, ← Real.rpow_add' hl (by linarith),
        sub_add_cancel, Real.rpow_one, ← Real.rpow_natCast_mul hq0.le 2]; norm_num
    _ ≤ L * q^(2*x) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)) hl
    _ ≤ L * (1-x/2) := by
      apply mul_le_mul_of_nonneg_left _ hl
      unfold q at *
      linarith

theorem three_lines_half (ha : 0 < a) (hab : a < b) (hr : r ∈ Icc a b)
    {f : ℂ → E} (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    {L U : ℝ} (hU : 16*U ≤ 9*L) (hhalf : (r-a)/(b-a) ≤ 1/2) (hL : ∀ z : ℂ, ‖z‖ = a → ‖f z‖ ≤ L)
    (hR : ∀ z : ℂ, ‖z‖ = b → ‖f z‖ ≤ U) :
    ‖f (r : ℂ)‖ ≤ L * (1 - ((r-a)/(b-a))/2) := by
  let g := f ∘ onStrip a b
  have hg : Differentiable ℂ g := by
    intro z
    have h : DifferentiableAt ℂ (onStrip a b) z := by unfold onStrip; fun_prop
    exact (hd (onStrip a b z) (Complex.exp_ne_zero _)).comp z h
  have hb := ha.trans hab
  have hr0 := ha.trans_le hr.1
  have bd : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 1) := by
    let K : Set ℂ := {z | ‖z‖ ∈ Icc a b}
    have hc : IsCompact K := by
      apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) b)
      · exact isClosed_Icc.preimage continuous_norm
      · intro z hz
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hz.2
    have hfc : ContinuousOn (norm ∘ f) K := by
      intro z hz
      have hz0 := norm_pos_iff.mp (ha.trans_le hz.1)
      exact (hd z hz0).continuousAt.norm.continuousWithinAt
    apply (hc.bddAbove_image hfc).mono
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨onStrip a b z, in_strip ha hab hz, rfl⟩
  let t := (Real.log r - Real.log a)/(Real.log b - Real.log a)
  have hba := sub_pos.mpr (Real.log_lt_log ha hab)
  have ht : t * (Real.log b - Real.log a) = Real.log r - Real.log a :=
    div_mul_cancel₀ _ hba.ne'
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (Real.log_le_log ha hr.1)) hba.le
  have h1 : t ≤ 1 := (div_le_one hba).mpr (by linarith [Real.log_le_log hr0 hr.2])
  have ht' : (t:ℂ) ∈ verticalClosedStrip 0 1 := ⟨h0,h1⟩
  have ht0 : onStrip a b t = (r:ℂ) := by
    unfold onStrip
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_exp,
      ht, add_sub_cancel, Real.exp_log hr0]
  have left (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖g z‖ ≤ L := by
    apply hL
    change z.re = 0 at hz
    rw [norm_strip, hz, show (0:ℝ)*(Real.log b-Real.log a) = 0 by simp, add_zero, Real.exp_log ha]
  have right (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖g z‖ ≤ U := by
    apply hR
    change z.re = 1 at hz
    rw [norm_strip, hz, one_mul, add_sub_cancel, Real.exp_log hb]
  have hu0 : 0 ≤ U := (norm_nonneg _).trans (hR b (by simp [hb.le]))
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' g ht'
    hg.diffContOnCl bd left right
  rw [show g (t:ℂ) = f r by simp [g, ht0], Complex.ofReal_re] at h
  apply h.trans
  have hcv := convexOn_exp.2 (Set.mem_univ (Real.log a)) (Set.mem_univ (Real.log b))
    (sub_nonneg.mpr h1) h0 (by ring)
  simp only [smul_eq_mul, Real.exp_log ha, Real.exp_log hb] at hcv
  rw [show (1-t)*Real.log a + t*Real.log b = Real.log r by linarith, Real.exp_log hr0] at hcv
  have htr : (r-a)/(b-a) ≤ t := (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  exact chord (by linarith) hu0 hU h0
    (div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hab.le)) hhalf htr

open Finset
variable {S : Finset ℕ} {U : ℕ → Series} {h V : Series} {M N c e : ℝ}

theorem combo_half (hr : r ∈ Set.Icc (1.0125:ℝ) 1.01325)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hmn : 16*N ≤ 9*M) (hh : AtMost r c h)
    (ha : CircleBound S h U 1.0125 M) (hb : CircleBound S h U 1.01325 N)
    (j : ℕ) (hj : r = radius (j+1)) :
    AtMost r (M * factor j * c) (combination S U (fun _ => 1)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hu := hh.nonneg
  have h0 := factor_pos j
  refine ⟨by positivity, fun T => ?_⟩
  rw [← norm_real_circle S T U hr0]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hL (z : ℂ) (hz : ‖z‖ = 1.0125) : ‖onCircle S T U r z‖ ≤ M*c :=
    ha.norm hm hr0 hh T z (norm_pos_iff.mp (by rw [hz]; norm_num)) hz
  have hR (z : ℂ) (hz : ‖z‖ = 1.01325) : ‖onCircle S T U r z‖ ≤ N*c :=
    hb.norm hn hr0 hh T z (norm_pos_iff.mp (by rw [hz]; norm_num)) hz
  have hx : (r-1.0125)/(1.01325-1.0125) ≤ (1:ℝ)/2 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1.01325-1.0125)).mpr
    rw [hj, radius, pow_succ]
    have : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  apply (three_lines_half (by norm_num) (by norm_num) hr (diff_circle S T U r)
    (by linarith [mul_le_mul_of_nonneg_right hmn hu]) hx hL hR).trans
  rw [hj, radius, factor, pow_add, pow_add]
  exact le_of_eq (by ring)

open Filter Topology

theorem interpolate_half (hm : 0 ≤ M) (hn : 0 ≤ N) (hmn : 16*N ≤ 9*M)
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
    exact combo_half ⟨(radius_gt _).le, radius_top _⟩ hm hn hmn hc h1 h2 j rfl
  obtain ⟨u,φ,hφ,hu,_⟩ := compact_subseq (radius_one (j+1)) (fun i => (bound i).within)
  have eq := fun i => solve_combo hstep hw he (range i) (fun _ => 1)
  refine ⟨u, Step.closed hu (fun i => (eq (φ i)).1), AtMost.closed hu (fun i => bound (φ i)), ?_⟩
  obtain ⟨_,bv⟩ := (hv.restrict (radius_pos _) (radius_top (j+1))).bounded
  have ht := derivG_limit e (radius_one _) bv (fun i => bound (φ i)) hu
  have hg := ((finite_tendsto h).comp hφ.tendsto_atTop).add ht
  apply tendsto_nhds_unique hg
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun i => (eq (φ i)).2.2.symm

theorem Estimates.half {e M N B R : ℝ} (h : Estimates e M N B R)
    (hm : 1 ≤ M) (hn : 0 ≤ N) (hmn : 16*N ≤ 9*M) (hb : 1 ≤ B)
    (hs : M*N*B*37*R ≤ 0.31) : HasSolution e := by
  obtain ⟨V,hp,h0,hv,hr,ha,hu,hb',hp'⟩ := h
  obtain ⟨K,hK⟩ := hv.bounded
  have ht : radius 0 = 1.01325 := by norm_num [radius]
  apply Data.solution (V := V) (M := M) (N := N) (B := B) (R := R) (K := K)
  exact ⟨hp, h0, ht.symm ▸ hK, ht.symm ▸ hr, ht.symm ▸ hb',
    interpolate_half (by linarith) hn hmn hv hb' ha hu, hp', hm, hb, hs⟩

end
end Theory.KitaevCut.Renewal.Newton
