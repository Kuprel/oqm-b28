import InsetWindowSequence

/-!
# Interpolating the two solution bounds

The three-lines estimate on the annulus gives the first two factors
at the two interior radii. All subsequent solves use the inner bound.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Newton.Window
open Filter Topology Finset
noncomputable section

variable {S : Finset ℕ} {U : ℕ → Series} {h V : Series} {e r M N c : ℝ}

theorem combo_bound {j : ℕ} (hr : r ∈ Set.Icc (1.01175:ℝ) 1.0125)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hmn : N ≤ 0.75*M) (hj : r = Thirds.radius (j+1)) (hh : AtMost r c h)
    (ha : CircleBound S h U 1.01175 M) (hb : CircleBound S h U 1.0125 N) :
    AtMost r (M * factor j * c) (combination S U (fun _ => 1)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hu := hh.nonneg
  have hf := factor_pos j
  refine ⟨by positivity, fun T => ?_⟩
  rw [← norm_real_circle S T U hr0]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hL (z : ℂ) (hz : ‖z‖ = 1.01175) : ‖onCircle S T U r z‖ ≤ M*c :=
    ha.norm hm hr0 hh T z (norm_pos_iff.mp (by rw [hz]; norm_num)) hz
  have hR (z : ℂ) (hz : ‖z‖ = 1.0125) : ‖onCircle S T U r z‖ ≤ N*c :=
    hb.norm hn hr0 hh T z (norm_pos_iff.mp (by rw [hz]; norm_num)) hz
  apply (three_lines (by norm_num) (by norm_num) hr (diff_circle S T U r)
    (mul_le_mul_of_nonneg_right (by linarith) hu) hL hR).trans
  have ht := mul_le_mul_of_nonneg_right hmn hu
  match j with
  | 0 | 1 =>
    subst r
    norm_num [Thirds.radius, factor]
    linarith
  | j+2 =>
    rw [show factor (j+2) = 1 from rfl, mul_one]
    exact sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hr.1) (by norm_num))
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by linarith : N ≤ M) hu)))

theorem interpolate (hm : 0 ≤ M) (hn : 0 ≤ N) (hmn : N ≤ 0.75*M)
    (hv : Weighted 1.0125 V) (hs : SolvesAt e 1.0125 N V)
    (ha : Lower e 1.01175 M V) (hb : Lower e 1.0125 N V) (j : ℕ) :
    SolvesAt e (Thirds.radius (j+1)) (M * factor j) V := by
  intro c h ho hc
  have aux (k : ℕ) : ∃ u, Step u ∧ Weighted 1.0125 u ∧ single k h + derivG e V u = 0 := by
    obtain ⟨b,hb⟩ := (single_weighted 1.0125 k h).bounded
    obtain ⟨u,hu,bu,eq⟩ := hs b _ (single_odd ho k) hb
    exact ⟨u, hu, bu.weighted, eq⟩
  choose U hstep hw he using aux
  let F := fun i => combination (range i) U (fun _ => 1)
  have bound (i : ℕ) : AtMost (Thirds.radius (j+1)) (M * factor j * c) (F i) := by
    have h1 := lower_combo (by norm_num) ha hstep hw he (range i)
    have h2 := lower_combo (by norm_num) hb hstep hw he (range i)
    exact combo_bound ⟨(Thirds.radius_gt _).le, Thirds.radius_top _⟩ hm hn hmn rfl hc h1 h2
  obtain ⟨u,φ,hφ,hu,_⟩ := compact_subseq (Thirds.radius_one (j+1)) (fun i => (bound i).within)
  have eq := fun i => solve_combo hstep hw he (range i) (fun _ => 1)
  refine ⟨u, Step.closed hu (fun i => (eq (φ i)).1), AtMost.closed hu (fun i => bound (φ i)), ?_⟩
  obtain ⟨_,bv⟩ := (hv.restrict (Thirds.radius_pos _) (Thirds.radius_top (j+1))).bounded
  have ht := derivG_limit e (Thirds.radius_one _) bv (fun i => bound (φ i)) hu
  have hg := ((finite_tendsto h).comp hφ.tendsto_atTop).add ht
  apply tendsto_nhds_unique hg
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun i => (eq (φ i)).2.2.symm


theorem solve {e M N B R : ℝ} (h : Estimates e M N B R)
    (hm : 1 ≤ M) (hn : 0 ≤ N) (hmn : N ≤ 0.75*M) (hb : 1 ≤ B)
    (hs : M*N*B*32*R ≤ 0.268) : HasSolution e := by
  obtain ⟨V,hp,h0,hv,hr,ha,hu,hb',hp'⟩ := h
  obtain ⟨K,hK⟩ := hv.bounded
  have ht : Thirds.radius 0 = 1.0125 := by norm_num [Thirds.radius]
  apply Data.solution (V := V) (M := M) (N := N) (B := B) (R := R) (K := K)
  exact ⟨hp, h0, ht.symm ▸ hK, ht.symm ▸ hr, ht.symm ▸ hb',
    interpolate (by linarith) hn hmn hv hb' ha hu, hp', hm, hb, hs⟩

end
end Theory.KitaevCut.Inset.Newton.Window

namespace Theory.KitaevCut.Inset.Window
open KitaevLimit Galerkin Set
noncomputable section

structure Budget (e R : ℝ) (a b : Row) (M N B : ℝ) : Prop where
  pos : 0 < e
  small : e ≤ 1
  lower : Ready a M
  upper : Ready b N
  bottom : 0 ≤ N
  order : N ≤ 0.75*M
  one : 1 ≤ M
  run : 1 ≤ B
  start : M*N*B*32*R ≤ 0.268

variable {e R M N B : ℝ} {a b : Row}

theorem Budget.at_forms (s : Budget e R a b M N B)
    (h : Forms e R a b) (hs : Newton.SplitBounds e B) : HasSolution e := by
  have he : e ∈ Icc (0:ℝ) 1 := ⟨s.pos.le,s.small⟩
  obtain ⟨V,hp,h0,hv,hr,ha,hb,hu⟩ := h.witness he s.lower s.upper
  exact Newton.Window.solve ⟨V,hp,h0,hv,hr,ha,hb,hu,hs⟩
    s.one s.bottom s.order s.run s.start

theorem Budget.solution (s : Budget e R a b M N B)
    (h : Tree.Single e R a b) (hs : Newton.SplitBounds e B) : HasSolution e :=
  s.at_forms (h.transfer ⟨s.pos.le,s.small⟩).machine.forms hs

theorem Budget.zero (s : Budget e R a b M N B)
    (h : Tree.Single e R a b) (hs : Newton.SplitBounds e B) : bulk e = 0 := by
  have hp := s.pos
  have ha : 0 < 2+e := by positivity
  apply zero_of_solution hp (by positivity) _ _ (s.solution h hs)
  · exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · field_simp
    ring

theorem Budget.cuts (s : Budget e R a b M N B)
    (h : Tree.Single e R a b) (hs : Newton.SplitBounds e B) (n : ℕ) :
    NegativeAt e n ∧ (D e n).det ≠ 0 := by
  have h' := negative_of_zero s.pos (s.zero h hs) n
  exact ⟨h',h'.regular⟩

theorem Budget.largest (s : Budget e R a b M N B)
    (h : Tree.Single e R a b) (hs : Newton.SplitBounds e B) (n : ℕ) :
    e ≤ lastLimit ∧ e < lastRoot n := by
  have h' := le_lastLimit_of_zero s.pos (s.zero h hs)
  exact ⟨h',h'.trans_lt (lastLimit_lt n)⟩

end
end Theory.KitaevCut.Inset.Window
