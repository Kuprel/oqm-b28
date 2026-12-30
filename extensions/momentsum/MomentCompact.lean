import MomentSigns
import FallSign

/-!
# Uniform witnesses above a positive minimum
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.InverseMoment
open Splice Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

def hit (n : ℕ) : Set ℝ :=
  {t | 0 < t ∧ t ≤ 1 ∧ 0 ≤ evaluate t (test n)}

theorem hit_away (ht : 0 < t) (ht' : t ≤ 1) (h : 0 ≤ evaluate t (test n)) :
    1/(2*((n:ℝ)+1)) ≤ t := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  rw [eval_test] at h
  have hh : 1/2 ≤ s^2 := le_of_not_gt fun ha => (test_of_small ht hu ha).not_ge h
  have hb := Descent.level_bound ht n
  rw [Descent.level,← signed_signal ht hu,div_le_iff₀ (by positivity)] at hb
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh,hb,mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith)
    (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem hit_compact (n : ℕ) : IsCompact (hit n) := by
  have hc : Continuous (fun t => evaluate t (test n)) :=
    (test n).continuous_eval₂ (Int.castRingHom ℝ)
  have hh : hit n = Icc (1/(2*((n:ℝ)+1))) 1 ∩
      {t | 0 ≤ evaluate t (test n)} := by
    ext z
    constructor
    · rintro ⟨hz,hz',h⟩
      exact ⟨⟨hit_away hz hz' h,hz'⟩,h⟩
    · rintro ⟨⟨hz,hz'⟩,h⟩
      exact ⟨lt_of_lt_of_le (by positivity) hz,hz',h⟩
  rw [hh]
  exact isCompact_Icc.inter_right (isClosed_le continuous_const hc)

theorem uniform_large (ht : 0 < t) (h : 9 < 2*bulk t*((n:ℝ)+1)) :
    0 < evaluate t (test n) := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  have ha : 1/(2+t) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
  have hr : 1-1/(2+t) = 1/(2+t)*(1+t) := by field_simp; ring
  have hh := (abs_le.mp (finite_error ht ha hr hu)).2
  change √(2*bulk t)*√((n:ℝ)+1) - 1/(2+t)*s ≤ 2 at hh
  have hb : 0 ≤ 2*bulk t := mul_nonneg (by norm_num) (density_nonneg ha)
  have hc : 3 < √(2*bulk t)*√((n:ℝ)+1) := by
    rw [← Real.sqrt_mul hb]
    exact (Real.lt_sqrt (by norm_num)).mpr (by linarith only [h])
  rw [eval_test]
  apply test_of_large ht hu
  by_contra! hs
  linarith only [hc,hh,ha.2,mul_le_mul_of_nonneg_left hs ha.1]

theorem compact_positive (ha : 0 < a) (ha' : a ≤ 1)
    (h : ∀ z ∈ Icc a 1, 0 < bulk z) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ z ∈ Icc a 1, 0 < evaluate z (test m) := by
  have hc : ContinuousOn bulk (Icc a 1) :=
    bulk_continuous.mono fun _ hz => ha.le.trans hz.1
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha') hc
  have hb := h _ hx
  obtain ⟨N,hN⟩ := exists_nat_gt (9/(2*bulk x))
  refine ⟨N,fun m hm z hz => uniform_large (ha.trans_le hz.1) ?_⟩
  have hh : 9/(2*bulk x) < (m:ℝ)+1 := hN.trans_le (by
    have hle : (N:ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  have hxz : bulk x ≤ bulk z := hmin hz
  linarith only [(div_lt_iff₀ (by positivity : 0 < 2*bulk x)).mp hh,
    mul_le_mul_of_nonneg_right hxz (show 0 ≤ (m:ℝ)+1 by positivity)]

end
end Theory.KitaevCut.InverseMoment
