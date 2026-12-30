import RenewalThirdsSolution

/-!
# A common bound at every radius after the first solve

The two endpoint inequalities and the upper solution property are
unchanged. Only their interpolation and the scalar hypothesis differ.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Newton.Thirds
open Filter Topology Finset
noncomputable section

variable {S : Finset ℕ} {U : ℕ → Series} {h V : Series} {e r M N c : ℝ}

theorem combo_bound (hr : r ∈ Set.Icc (1.0125:ℝ) 1.01325)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hmn : N ≤ M) (hh : AtMost r c h)
    (ha : CircleBound S h U 1.0125 M) (hb : CircleBound S h U 1.01325 N) :
    AtMost r (M * c) (combination S U (fun _ => 1)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hu := hh.nonneg
  refine ⟨by positivity, fun T => ?_⟩
  rw [← norm_real_circle S T U hr0]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hL (z : ℂ) (hz : ‖z‖ = 1.0125) : ‖onCircle S T U r z‖ ≤ M*c :=
    ha.norm hm hr0 hh T z (norm_pos_iff.mp (by rw [hz]; norm_num)) hz
  have hR (z : ℂ) (hz : ‖z‖ = 1.01325) : ‖onCircle S T U r z‖ ≤ N*c :=
    hb.norm hn hr0 hh T z (norm_pos_iff.mp (by rw [hz]; norm_num)) hz
  apply (three_lines (by norm_num) (by norm_num) hr (diff_circle S T U r)
    (mul_le_mul_of_nonneg_right (by linarith) hu) hL hR).trans
  exact sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hr.1) (by norm_num))
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hmn hu)))

theorem interpolate (hm : 0 ≤ M) (hn : 0 ≤ N) (hmn : N ≤ M)
    (hv : Weighted 1.01325 V) (hs : SolvesAt e 1.01325 N V)
    (ha : Lower e 1.0125 M V) (hb : Lower e 1.01325 N V) (j : ℕ) :
    SolvesAt e (radius (j+1)) M V := by
  intro c h ho hc
  have aux (k : ℕ) : ∃ u, Step u ∧ Weighted 1.01325 u ∧ single k h + derivG e V u = 0 := by
    obtain ⟨b,hb⟩ := (single_weighted 1.01325 k h).bounded
    obtain ⟨u,hu,bu,eq⟩ := hs b _ (single_odd ho k) hb
    exact ⟨u, hu, bu.weighted, eq⟩
  choose U hstep hw he using aux
  let F := fun i => combination (range i) U (fun _ => 1)
  have bound (i : ℕ) : AtMost (radius (j+1)) (M*c) (F i) := by
    have h1 := lower_combo (by norm_num) ha hstep hw he (range i)
    have h2 := lower_combo (by norm_num) hb hstep hw he (range i)
    exact combo_bound ⟨(radius_gt _).le, radius_top _⟩ hm hn hmn hc h1 h2
  obtain ⟨u,φ,hφ,hu,_⟩ := compact_subseq (radius_one (j+1)) (fun i => (bound i).within)
  have eq := fun i => solve_combo hstep hw he (range i) (fun _ => 1)
  refine ⟨u, Step.closed hu (fun i => (eq (φ i)).1), AtMost.closed hu (fun i => bound (φ i)), ?_⟩
  obtain ⟨_,bv⟩ := (hv.restrict (radius_pos _) (radius_top (j+1))).bounded
  have ht := derivG_limit e (radius_one _) bv (fun i => bound (φ i)) hu
  have hg := ((finite_tendsto h).comp hφ.tendsto_atTop).add ht
  apply tendsto_nhds_unique hg
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun i => (eq (φ i)).2.2.symm


theorem solve {e M N B R : ℝ} (h : Estimates e M N B R)
    (hm : 1 ≤ M) (hn : 0 ≤ N) (hmn : N ≤ M) (hb : 1 ≤ B)
    (hs : M*N*B*32*R ≤ 0.25) : HasSolution e := by
  obtain ⟨V,hp,h0,hv,hr,ha,hu,hb',hp'⟩ := h
  obtain ⟨K,hK⟩ := hv.bounded
  have ht : radius 0 = 1.01325 := by norm_num [radius]
  apply Data.solution (V := V) (M := M) (N := N) (B := B) (R := R) (K := K)
  exact ⟨hp, h0, ht.symm ▸ hK, ht.symm ▸ hr, ht.symm ▸ hb',
    interpolate (by linarith) hn hmn hv hb' ha hu, hp', hm, hb, hs⟩

end
end Theory.KitaevCut.Renewal.Newton.Thirds
