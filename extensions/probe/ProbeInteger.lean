import ProbeCriterion

/-!
# The sparse integer condition and its alternative
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

open MeasureTheory

theorem few_iff {d : ℕ} (hd : 0 < d) (hm : 0 < m) :
    d * missing m < m ↔ (missing m:ℝ)/(m:ℝ) < 1/(d:ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_lt_div_iff₀ hm' hd',one_mul,mul_comm (missing m:ℝ)]
  norm_cast

theorem eventually_few (hp : FirstZero p) (hl : 11/24 ≤ p) (h : PathGap.Interval p)
    (d : ℕ) (hd : 0 < d) : ∃ k : ℕ, ∀ m ≥ k, d * missing m < m := by
  have ht := (single_iff hp hl).mp h
  obtain ⟨l,hf⟩ := Metric.tendsto_atTop.mp ht (1/(d:ℝ)) (by positivity)
  refine ⟨l+1,fun m hm => (few_iff hd (by omega : 0 < m)).mpr ?_⟩
  have hh := hf m (by omega)
  rw [Real.dist_eq,sub_zero] at hh
  exact (abs_lt.mp hh).2

theorem eventually_many (hp : FirstZero p) (hl : 11/24 ≤ p) (h : ¬ PathGap.Interval p) :
    ∃ d : ℕ, 0 < d ∧ ∀ m ≥ d, m ≤ d * missing m := by
  let v := volume.real (returns p)
  have hv : 0 < v/2 := half_pos (return_positive hp h)
  obtain ⟨l,hf⟩ := Metric.tendsto_atTop.mp (missing_limit hp hl) _ hv
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(v/2))
  have hk0 : (0:ℝ) < k := (by positivity : (0:ℝ) < 1/(v/2)).trans hk
  have hd : 0 < max l k := Nat.lt_of_lt_of_le (by exact_mod_cast hk0) (le_max_right _ _)
  have hw : (k:ℝ) ≤ (max l k:ℕ) := by exact_mod_cast (le_max_right l k)
  have hc := (div_lt_iff₀ hv).mp (hk.trans_le hw)
  have h3 : 1/((max l k:ℕ):ℝ) < v/2 :=
    (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm];exact hc)
  refine ⟨max l k,hd,fun m hm => le_of_not_gt ?_⟩
  intro hu
  have hm0 := hd.trans_le hm
  have h1 := (few_iff hd hm0).mp hu
  have h2 := hf m ((le_max_left _ _).trans hm)
  rw [Real.dist_eq,abs_lt] at h2
  have hy : (missing m:ℝ)/(24*m) ≤ (missing m:ℝ)/m := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith only [show (0:ℝ) < m by exact_mod_cast hm0])
  unfold v at h3 h2
  linarith only [hy,h1,h2.1,h3]

theorem integer_criterion (hp : FirstZero p) (hl : 11/24 ≤ p) :
    PathGap.Interval p ↔ ∀ d : ℕ, 0 < d → ∃ m ≥ d, d * missing m < m := by
  constructor
  · intro h d hd
    obtain ⟨k,hk⟩ := eventually_few hp hl h d hd
    exact ⟨max k d,le_max_right _ _,hk _ (le_max_left _ _)⟩
  · intro h
    by_contra hh
    obtain ⟨d,hd,hw⟩ := eventually_many hp hl hh
    obtain ⟨m,hm,hc⟩ := h d hd
    exact (hw m hm).not_gt hc

end
end Theory.KitaevPauli.Ring.Probe
