import RenewalInterpolation

/-!
# From the two endpoint estimates to the B28 consequences

The only data outside these proofs are estimates on one series and its
linearization, and the two bounds on quadratic products. The rational
Newton budgets are checked here for the point and interval separately.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Newton
open Set KitaevLimit
noncomputable section

def Estimates (e M N B R : ℝ) : Prop :=
  ∃ V : Series, grade V = V ∧ V [] = e/2 ∧ Weighted 1.01325 V ∧
    AtMost 1.01325 R (G e V) ∧ Lower e 1.0125 M V ∧ Lower e 1.01325 N V ∧
    SolvesAt e 1.01325 N V ∧ SplitBounds e B

theorem Estimates.solution {e M N B R : ℝ} (h : Estimates e M N B R)
    (hm : 1 ≤ M) (hn : 0 ≤ N) (hmn : 2*N ≤ M) (hb : 1 ≤ B)
    (hs : M*N*B*37*R ≤ 0.31) : HasSolution e := by
  obtain ⟨V,hp,h0,hv,hr,ha,hu,hb',hp'⟩ := h
  obtain ⟨K,hK⟩ := hv.bounded
  have ht : radius 0 = 1.01325 := by norm_num [radius]
  apply Data.solution (V := V) (M := M) (N := N) (B := B) (R := R) (K := K)
  exact ⟨hp, h0, ht.symm ▸ hK, ht.symm ▸ hr, ht.symm ▸ hb',
    interpolate (by linarith) hn hmn hv hb' ha hu, hp', hm, hb, hs⟩

def CenterEstimates := Estimates (6383/50000) 700 350 3.12 0.0000000109

def IntervalEstimates : Prop :=
  ∀ e ∈ Icc (6/47 : ℝ) (255321/2000000), Estimates e 780 360 3.12 0.00000000956

theorem center_solution (h : CenterEstimates) : HasSolution (6383/50000) :=
  Estimates.solution h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem center_zero (h : CenterEstimates) : densityE (50000/106383) = 0 :=
  center (center_solution h)

theorem interval_solutions (h : IntervalEstimates) : OnInterval := by
  intro e he
  exact Estimates.solution (h e he) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem zero_interval (h : IntervalEstimates) : ShortInterval.ZeroInterval :=
  interval_of_solutions (interval_solutions h)

theorem first {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : IntervalEstimates) : p ≤ 2000000/4255321 ∧ p < 47/100 :=
  first_zero hp (interval_solutions h)

theorem cut (h : IntervalEstimates) {e : ℝ}
    (he : e ∈ Icc (6/47 : ℝ) (255321/2000000)) (n : ℕ) :
    NegativeAt e n ∧ (D e n).det ≠ 0 :=
  all_sizes (interval_solutions h) he n

theorem sites_503 (h : IntervalEstimates) :
    NegativeAt (6/47) 502 ∧ (D (6/47) 502).det ≠ 0 := at_503 (interval_solutions h)

theorem last (h : IntervalEstimates) (n : ℕ) :
    255321/2000000 ≤ lastLimit ∧ 255321/2000000 < lastRoot n :=
  largest_roots (interval_solutions h) n

end
end Theory.KitaevCut.Renewal.Newton
