import SpliceSignal

/-!
# A comparison criterion for a single transition
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Splice
open Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {p : ℝ}

def Comparable : Prop :=
  ∀ e t : ℝ, 0 < e → e < t →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, signal e n ≤ K * signal t n

theorem compare_positive (he : 0 < e) (ht : 0 < t) (hp : 0 < bulk t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, signal e n ≤ K * signal t n := by
  let k := √(2*bulk e)/√(2*bulk t)
  have hk : 0 ≤ k := by unfold k; positivity
  have hy : k*√(2*bulk t) = √(2*bulk e) := div_mul_cancel₀ _ (by positivity)
  have hx : 0 < e/(2+e) := by positivity
  refine ⟨(2+k*(2+t/(2+t))) / (e/(2+e)),by positivity,fun n => ?_⟩
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hx).mpr
  have h1 := (abs_le.mp (signal_error he n)).1
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (signal_error ht n)).2 hk
  have h3 := mul_le_mul_of_nonneg_left (signal_ge ht n)
    (show 0 ≤ 2+2*k by positivity)
  rw [mul_sub,← mul_assoc,hy] at h2
  linarith only [h1,h2,h3]

theorem compare_zero (he : 0 < e) (ht : 0 < t) (hz : bulk e = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, signal e n ≤ K * signal t n := by
  have hp : 0 < √2*e := by positivity
  refine ⟨1/(√2*e),by positivity,fun n => ?_⟩
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hp,mul_comm]
  exact ((signal_test he).mp hz n).le.trans (signal_ge ht n)

theorem propagate_zero (he : 0 < e) (ht : 0 < t) (hz : bulk t = 0)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ∃ n ≥ N, signal e n ≤ K * signal t n) :
    bulk e = 0 := by
  obtain ⟨K,hK,h⟩ := h
  refine (bounded_signal he).mpr ⟨K*(1/(√2*t)),fun N => ?_⟩
  obtain ⟨n,hn,hu⟩ := h N
  refine ⟨n,hn,hu.trans (mul_le_mul_of_nonneg_left ?_ hK)⟩
  rw [le_div_iff₀ (by positivity : 0 < √2*t),mul_comm]
  exact ((signal_test ht).mp hz n).le

theorem single_of_tail
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∀ e t : ℝ, 0 < e → e < t → t ≤ lastLimit →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ∃ n ≥ N, signal e n ≤ K * signal t n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  intro α ha
  rcases ha.2.eq_or_lt with ha'|ha'
  · rw [ha']; exact density_half
  rcases ha.1.eq_or_lt with hl|hl
  · rw [← hl]; exact hp.1.2
  rw [first_zero_eq hp] at hl
  have hl' := rootLimit_mem.1.trans rootLimit_le_lastLimit
  have hα : 0 < α := lt_trans (by positivity) hl
  have he : 0 < (1-2*α)/α := div_pos (by linarith) hα
  have lt : (1-2*α)/α < lastLimit := by
    rw [div_lt_iff₀ hα]
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2+lastLimit)).mp hl]
  have hz := propagate_zero he (he.trans lt) lastLimit_zero (h _ _ he lt le_rfl)
  rw [bulk,of_coupling hα] at hz
  exact hz

theorem interval_iff
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Comparable := by
  constructor
  · intro h e t he het
    have ht := he.trans het
    have ha : 1/(2+t) ∈ Icc (0:ℝ) (1/2) :=
      ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
    have hb : 1/(2+e) ≤ (1:ℝ)/2 :=
      (div_le_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)
    rcases (show 0 ≤ bulk t from density_nonneg ha).eq_or_lt with hz|hz
    · have hle : 1/(2+t) ≤ 1/(2+e) := by
        rw [div_le_div_iff₀ (by positivity : 0 < 2+t) (by positivity : 0 < 2+e)]
        linarith
      exact compare_zero he ht (h _ ⟨(hp.2 ⟨ha,hz.symm⟩).trans hle,hb⟩)
    exact compare_positive he ht hz
  · intro h
    apply single_of_tail hp
    intro e t he het _
    obtain ⟨K,hK,hu⟩ := h e t he het
    exact ⟨K,hK,fun n => ⟨n,le_rfl,hu n⟩⟩

theorem single_of_monotone
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∀ n, MonotoneOn (fun t => signal t n) (Ioc 0 lastLimit)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  refine single_of_tail hp fun e t he het ht =>
    ⟨1,zero_le_one,fun n => ⟨n,le_rfl,?_⟩⟩
  rw [one_mul]
  exact h n ⟨he,het.le.trans ht⟩ ⟨he.trans het,ht⟩ het.le

end
end Theory.KitaevCut.Splice
