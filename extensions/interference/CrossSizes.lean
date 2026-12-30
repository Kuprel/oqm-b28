import CrossCompare

/-! # Rational comparisons on the whole interval through a zero -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Interference
open Closure Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


def numerator (x t : ℝ) := x^2*(1+2*t^2)+2*cost x*t^2-2*x*(1-x)*t

theorem interpolate {x c t : ℝ} (ha : 0 < α) (hx : α ≤ x) (ht : 0 ≤ t)
    (h₁ : 2*t^2 < c*(1+2*t^2)) (h₂ : numerator x t < c*(1+2*t^2)) :
    numerator α t < c*(1+2*t^2) := by
  have hp := ha.trans_le hx
  have h := add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr hx))
    (mul_lt_mul_of_pos_left h₂ ha)
  have k : 0 ≤ α*(x-α)*x*(1+22*t^2+2*t) := by
    have := sub_nonneg.mpr hx
    positivity
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold numerator cost at *
  linarith

theorem total {x c t : ℝ} (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hx : α ≤ x) (ht : 0 ≤ t) (h₁ : 2*t^2 < c*(1+2*t^2))
    (h₂ : numerator x t < c*(1+2*t^2))
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E ≤ ceiling α ∧ E < c := by
  have hh := Ioo_subset_Icc_self ha
  refine ⟨Ring.energy_pos (by omega) ha hE,optimized hh hz hN hE,?_⟩
  have h := interpolate ha.1 hx ht h₁ h₂
  unfold numerator at h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hN
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 1+2*t^2)
  linarith [joint_aux hh hz hE t]

theorem sizes {x c d t : ℝ} (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hx : α ≤ x) (ht : 0 ≤ t) (h₁ : 2*t^2 < c*(1+2*t^2))
    (h₂ : numerator x t < c*(1+2*t^2)) (hd : c ≤ 503*d)
    {N : ℕ} [NeZero N] (hN : 503 ≤ N) {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E < c ∧ 0 < E / N ∧ E / N < d := by
  have h : (503:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hp,_,hu⟩ := total ha hz hx ht h₁ h₂ (by omega : 4 ≤ N) hE
  have hn : (0:ℝ) < N := by linarith
  refine ⟨hp,hu,div_pos hp hn,(div_lt_iff₀ hn).mpr ?_⟩
  nlinarith [show 0 < d by linarith]

theorem near_047 (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hx : α ≤ 50000/106383) {N : ℕ} [NeZero N] (hN : 503 ≤ N)
    {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E < 0.1529962621 ∧ 0 < E / N ∧ E / N < 0.0003041675191 :=
  sizes (t := 0.27259595) ha hz hx (by norm_num) (by norm_num)
    (by norm_num [numerator,cost]) (by norm_num) hN hE

theorem near_046961 (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hx : α ≤ 100000/212943) {N : ℕ} [NeZero N] (hN : 503 ≤ N)
    {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E < 0.152468363 ∧ 0 < E / N ∧ E / N < 0.000303118018 :=
  sizes (t := 0.27326745) ha hz hx (by norm_num) (by norm_num)
    (by norm_num [numerator,cost]) (by norm_num) hN hE

end
end Theory.KitaevBlock.Interference
