import StepGainReturn

/-!
# Single transition tests using one-pin step comparisons
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.StepGain
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Splice Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {ε : ℝ} (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem single_iff_series (he : 0 < ε) :
    (∀ r ∈ Icc p (1/2 : ℝ), densityE r = 0) ↔
      ∀ n a, 0 < a → (D a n).det = 0 → ∀ b ∈ Ioo a (a+ε), ¬ Summable (compareAt a b) := by
  constructor
  · intro ok n a ha hr b hb hs
    exact (positive_right hp ok ha hr hb.1).ne'
      ((compare_iff ha (bulk_pos_of_root ha hr) (ha.trans hb.1)).mp hs)
  · intro test
    by_contra hfail
    obtain ⟨n,a,b,ha,hr,hb,hz,_⟩ := close_roots hp hfail he
    exact test n a ha hr b hb ((compare_iff ha (bulk_pos_of_root ha hr) (ha.trans hb.1)).mpr hz)

theorem single_iff_hits (he : 0 < ε) :
    (∀ r ∈ Icc p (1/2 : ℝ), densityE r = 0) ↔
      ∀ n a, 0 < a → (D a n).det = 0 → ∀ b ∈ Ioo a (a+ε),
        ∃ K ≥ 0, ¬ Summable (Turn.harmonic {j | Hit a b K j}) := by
  constructor
  · intro ok n a ha hr b hb
    exact ⟨1,zero_le_one,large_of_cofinal _
      (eventually_hit ha (ha.trans hb.1) (positive_right hp ok ha hr hb.1))⟩
  · intro test
    by_contra hfail
    obtain ⟨n,a,b,ha,hr,hb,hz,_⟩ := close_roots hp hfail he
    obtain ⟨K,hK,h⟩ := test n a ha hr b hb
    exact h (few_hits ha (bulk_pos_of_root ha hr) (ha.trans hb.1) hz hK)

theorem single_of_finite (he : 0 < ε)
    (test : ∀ n a, 0 < a → (D a n).det = 0 → ∃ K ≥ 0, ∀ L > 0,
      ∃ᶠ N in atTop, ∀ b ∈ Ioo a (a+ε), (D b N).det = 0 → L < score a b K N) :
    ∀ r ∈ Icc p (1/2 : ℝ), densityE r = 0 := by
  by_contra hfail
  obtain ⟨n,a,ha,hr,C,hC,h⟩ := moving hp hfail he
  obtain ⟨K,hK,hf⟩ := test n a ha hr
  obtain ⟨N,hN,b,hb,hz,hbnd⟩ := ((hf (K*C+1) (by positivity)).and_eventually h).exists
  linarith only [hbnd K hK,hN b hb hz]

theorem single_of_order (he : 0 < ε)
    (test : ∀ n a, 0 < a → (D a n).det = 0 → ∃ K ≥ 0, ∃ S,
      ¬ Summable (Turn.harmonic S) ∧
      ∃ᶠ N in atTop, ∀ b ∈ Ioo a (a+ε), (D b N).det = 0 → ∀ i < N, i ∈ S → Hit a b K i) :
    ∀ r ∈ Icc p (1/2 : ℝ), densityE r = 0 := by
  by_contra hfail
  obtain ⟨n,a,ha,hr,C,_,h⟩ := moving hp hfail he
  obtain ⟨K,hK,S,hS,hf⟩ := test n a ha hr
  refine hS (summable_of_sum_range_le (c := K*C) (harmonic_nonneg S) ?_)
  intro M
  obtain ⟨N,hN,hm,b,hb,hz,hbnd⟩ := (hf.and_eventually ((eventually_ge_atTop M).and h)).exists
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => harmonic_nonneg S i)).trans
    (le_trans ?_ (hbnd K hK))
  apply sum_le_sum
  intro i hi
  by_cases hsi : i ∈ S
  · rw [Turn.harmonic,indicator_of_mem hsi,Turn.harmonic,
      indicator_of_mem (show i ∈ {j | Hit a b K j} from hN b hb hz i (mem_range.mp hi) hsi)]
  · rw [Turn.harmonic,indicator_of_notMem hsi]
    exact harmonic_nonneg _ _

end
end Theory.KitaevCut.StepGain
