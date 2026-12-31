import StepGainBudget

/-!
# Comparing steps even with a loss that grows with length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.StepGain
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Splice Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def Hit (a b K : ℝ) (i : ℕ) : Prop :=
  gain a i ≤ K * ((i:ℝ)+1) * gain b i ∨
    inc a i ≤ K * weight i * inc b i

theorem hit_le (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) (i : ℕ) :
    Turn.harmonic {j | Hit a b K j} i ≤ K * compareAt a b i := by
  have f := gain_pos ha i
  have g := inc_pos ha i
  have w := weight_pos i
  have x : 0 < (i:ℝ) + 1 := by positivity
  by_cases hi : Hit a b K i
  · rw [Turn.harmonic,indicator_of_mem (show i ∈ {j | Hit a b K j} from hi),
      compareAt,mul_add]
    rcases hi with hi|hi
    · apply le_add_of_le_of_nonneg _
        (mul_nonneg hK (div_pos (inc_pos hb i) (mul_pos w g)).le)
      rw [← mul_div_assoc,div_le_div_iff₀ x f]
      linarith only [hi]
    · apply le_add_of_nonneg_of_le (mul_nonneg hK (div_pos (gain_pos hb i) f).le)
      rw [← mul_div_assoc,div_le_div_iff₀ x (mul_pos w g),← weight_sq]
      linarith only [mul_le_mul_of_nonneg_left hi w.le]
  · rw [Turn.harmonic,indicator_of_notMem (show i ∉ {j | Hit a b K j} from hi)]
    exact mul_nonneg hK ((gain_pos hb i).le.trans (lower_compare ha hb i))

def score (a b K : ℝ) (N : ℕ) := ∑ i ∈ range N, Turn.harmonic {j | Hit a b K j} i

theorem score_le (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) (N : ℕ) :
    score a b K N ≤ K * ∑ i ∈ range N, compareAt a b i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => hit_le ha hb hK i

theorem score_budget (ha : 0 < a) (hr : (D a n).det = 0) :
    ∃ C > 0, ∀ N b, a ≤ b → (D b N).det = 0 →
      ∀ K ≥ 0, score a b K N ≤ K * C := by
  obtain ⟨C,hC,h⟩ := root_budget ha hr
  exact ⟨C,hC,fun N b hab hb _ hK =>
    (score_le ha (ha.trans_le hab) hK N).trans
      (mul_le_mul_of_nonneg_left (h N b hab hb) hK)⟩

theorem few_hits (ha : 0 < a) (hp : 0 < bulk a) (hb : 0 < b) (hz : bulk b = 0)
    (hK : 0 ≤ K) : Summable (Turn.harmonic {j | Hit a b K j}) :=
  Summable.of_nonneg_of_le (harmonic_nonneg _) (hit_le ha hb hK)
    (((compare_iff ha hp hb).mpr hz).mul_left K)

theorem eventually_hit (ha : 0 < a) (hb : 0 < b) (hp : 0 < bulk b) :
    ∀ᶠ i in atTop, Hit a b 1 i := by
  obtain ⟨x,hx,h⟩ := separated hb hp
  obtain ⟨k,hk⟩ := exists_nat_gt (1/x)
  filter_upwards [h,eventually_ge_atTop k] with i hi hik
  have hki : (k:ℝ) ≤ i := by exact_mod_cast hik
  have hr : 1 ≤ ((i:ℝ)+1)*x := (div_le_iff₀ hx).mp (by linarith only [hk,hki])
  left
  rw [one_mul]
  exact (gain_le ha i).trans (hr.trans (mul_le_mul_of_nonneg_left hi.le (by positivity)))

end
end Theory.KitaevCut.StepGain
