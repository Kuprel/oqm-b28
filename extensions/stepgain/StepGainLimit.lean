import StepGainScale

/-!
# The change of the vacuum signal has two different size regimes
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.StepGain
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Splice Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem size_signal (ht : 0 < t) (hb : 0 < bulk t) :
    ∃ k > 0, ∀ᶠ n in atTop, weight n * inc t n < k := by
  let a := √(2*bulk t) / (t/(2+t))
  have ha : 0 < a := by unfold a; positivity
  have h : Tendsto (fun n => signal t n / weight n) atTop (𝓝 a) := signal_limit ht
  refine ⟨2/a,by positivity,?_⟩
  filter_upwards [(tendsto_order.mp h).1 (a/2) (by linarith)] with n hn
  have h1 := (lt_div_iff₀ (weight_pos n)).mp hn
  have h2 := mul_lt_mul_of_pos_left h1 (inc_pos ht n)
  have h3 := mul_nonneg (inc_pos ht n).le (show 0 ≤ signal t (n+1) by
    linarith [signal_ge ht (n+1)])
  have h4 := gain_le ht n
  rw [factor] at h4
  apply (lt_div_iff₀ ha).mpr
  linarith only [h2,h3,h4]

theorem laws (ht : 0 < t) (hb : 0 < bulk t) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ n in atTop, c < gain t n ∧ gain t n ≤ 1 ∧
      c < weight n * inc t n ∧ weight n * inc t n < K := by
  obtain ⟨x,hx,a⟩ := separated ht hb
  obtain ⟨y,hy,b⟩ := separated_inc ht hb
  obtain ⟨k,hk,d⟩ := size_signal ht hb
  refine ⟨min x y,k,lt_min hx hy,hk,?_⟩
  filter_upwards [a,b,d] with n hn hm hi
  exact ⟨(min_le_left _ _).trans_lt hn,gain_le ht n,(min_le_right _ _).trans_lt hm,hi⟩

theorem sum_inc (t : ℝ) (m : ℕ) :
    ∑ i ∈ range m, inc t i = signal t m - signal t 0 :=
  sum_range_sub (signal t) m

theorem sum_gain (t : ℝ) (m : ℕ) :
    ∑ i ∈ range m, gain t i = signal t m ^ 2 - signal t 0 ^ 2 :=
  sum_range_sub (fun i => signal t i ^ 2) m

theorem finite_gain (ht : 0 < t) (hz : bulk t = 0) : Summable (gain t) := by
  refine summable_of_sum_range_le (c := (1/2)/t^2) (fun n => (gain_pos ht n).le) ?_
  intro n
  have h := total_bounded ht hz n
  rw [total,mul_pow] at h
  rw [sum_gain,le_div_iff₀ (by positivity)]
  nlinarith only [h,mul_nonneg (sq_nonneg (signal t 0)) (sq_nonneg t)]

theorem finite_inc (ht : 0 < t) (hz : bulk t = 0) : Summable (inc t) := by
  refine Summable.of_nonneg_of_le (fun n => (inc_pos ht n).le) ?_ (finite_gain ht hz)
  intro n
  rw [factor]
  exact le_mul_of_one_le_right (inc_pos ht n).le
    (by linarith [signal_ge ht n,signal_ge ht (n+1)])

theorem zero_iff_inc (ht : 0 < t) : bulk t = 0 ↔ Summable (inc t) := by
  refine ⟨finite_inc ht,fun h => (bounded_signal ht).mpr ?_⟩
  refine ⟨signal t 0 + ∑' i, inc t i,fun n => ⟨n,le_rfl,?_⟩⟩
  have a := h.sum_le_tsum (range n) (fun i _ => (inc_pos ht i).le)
  rw [sum_inc] at a
  linarith

end
end Theory.KitaevCut.StepGain
