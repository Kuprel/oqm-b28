import FrontierOverlap

/-!
# A single unbounded family of integer comparisons
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Frontier
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

def narrow (n d : ℕ) : Prop := d * overlap n < spanN n

theorem narrow_iff {d : ℕ} (hd : 0 < d) :
    narrow n d ↔ (overlap n:ℝ) / spanN n < 1/(d:ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [narrow,div_lt_div_iff₀ (span_pos n) hd',one_mul,mul_comm (overlap n:ℝ)]
  norm_cast

theorem narrow_eventually (hp : FirstZero p) (hl : 11/24 < p) (h : Interval p)
    (d : ℕ) (hd : 0 < d) : ∃ m : ℕ, ∀ n ≥ m, narrow n d := by
  have ht := (overlap_vanishes hp hl).mp h
  obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp ht (1/(d:ℝ)) (by positivity)
  refine ⟨m,fun n hn => (narrow_iff hd).mpr ?_⟩
  have hh := hm n hn
  rw [Real.dist_eq,sub_zero] at hh
  exact (abs_lt.mp hh).2

theorem wide_eventually (hp : FirstZero p) (hl : 11/24 < p) (h : ¬ Interval p) :
    ∃ d : ℕ, 0 < d ∧ ∀ n ≥ d, spanN n ≤ d * overlap n := by
  have he : 0 < (finalPoint-p)/2 := half_pos (sub_pos.mpr
    (lt_of_le_of_ne (first_le_final hp) fun hh => h ((interval_iff_final hp).mpr hh.symm)))
  obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp (overlap_limit hp hl) _ he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/((finalPoint-p)/2))
  have hk0 : (0:ℝ) < k := (by positivity : (0:ℝ) < 1/((finalPoint-p)/2)).trans hk
  have hd : 0 < max m k := Nat.lt_of_lt_of_le (by exact_mod_cast hk0) (le_max_right _ _)
  refine ⟨max m k,hd,fun n hn => le_of_not_gt ?_⟩
  intro hu
  have hw : (k:ℝ) ≤ (max m k:ℕ) := by exact_mod_cast (le_max_right m k)
  have hc := (div_lt_iff₀ he).mp (hk.trans_le hw)
  have h1 := (narrow_iff hd).mp (show narrow n (max m k) from hu)
  have h2 := hm n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq,abs_lt] at h2
  have h3 : 1/((max m k:ℕ):ℝ) < (finalPoint-p)/2 :=
    (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm];exact hc)
  linarith only [h1,h2.1,h3]

theorem single_iff_integer (hp : FirstZero p) (hl : 11/24 < p) :
    Interval p ↔ ∀ d : ℕ, 0 < d → ∃ n ≥ d, d * overlap n < spanN n := by
  constructor
  · intro h d hd
    obtain ⟨m,hm⟩ := narrow_eventually hp hl h d hd
    exact ⟨max m d,le_max_right _ _,hm _ (le_max_left _ _)⟩
  · intro h
    by_contra hh
    obtain ⟨d,hd,hw⟩ := wide_eventually hp hl hh
    obtain ⟨n,hn,hc⟩ := h d hd
    exact (hw n hn).not_gt hc

theorem single_iff_eventual (hp : FirstZero p) (hl : 11/24 < p) :
    Interval p ↔ ∀ d : ℕ, 0 < d → ∃ m : ℕ, ∀ n ≥ m, d * overlap n < spanN n := by
  refine ⟨narrow_eventually hp hl,fun h => (single_iff_integer hp hl).mpr ?_⟩
  intro d hd
  obtain ⟨m,hm⟩ := h d hd
  exact ⟨max m d,le_max_right _ _,hm _ (le_max_left _ _)⟩

end
end Theory.KitaevPauli.Ring.Frontier
