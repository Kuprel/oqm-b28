import RenewalStrip

/-!
# Finite vectors for interpolation of the inverse

The index at the output records a length and a word of that length.
Real and imaginary parts of the input coefficients are handled by
separate applications of a real inverse estimate.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Newton
open Finset
noncomputable section

def combination (S : Finset ℕ) (U : ℕ → Series) (c : ℕ → ℝ) : Series :=
  ∑ k ∈ S, c k • U k

def cost (S : Finset ℕ) (h : Series) (s : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ S, (c k * s^k * size k h)^2

theorem cost_nonneg (S : Finset ℕ) (h : Series) (s : ℝ) (c : ℕ → ℝ) :
    0 ≤ cost S h s c := sum_nonneg fun _ _ => sq_nonneg _

def reWeight (r : ℝ) (z : ℂ) (k : ℕ) := (((r:ℂ)/z)^k).re

def imWeight (r : ℝ) (z : ℂ) (k : ℕ) := (((r:ℂ)/z)^k).im

abbrev Output (T : Finset ℕ) := Σ n : T, Cube n.val

def onCircle (S T : Finset ℕ) (U : ℕ → Series) (r : ℝ) (z : ℂ) :
    EuclideanSpace ℂ (Output T) :=
  WithLp.toLp 2 fun p =>
    z^p.1.val * ∑ k ∈ S, ((r:ℂ)/z)^k * (layer p.1.val (U k) p.2 : ℂ)

theorem diff_circle (S T : Finset ℕ) (U : ℕ → Series) (r : ℝ) (z : ℂ) (hz : z ≠ 0) :
    DifferentiableAt ℂ (onCircle S T U r) z := by
  apply (differentiableAt_piLp 2).mpr
  intro p
  change DifferentiableAt ℂ
    (fun z : ℂ => z^p.1.val * ∑ k ∈ S, ((r:ℂ)/z)^k * (layer p.1.val (U k) p.2 : ℂ)) z
  fun_prop (disch := assumption)

theorem weight_id {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    ((reWeight r z k)^2 + (imWeight r z k)^2) * (‖z‖^k)^2 = (r^k)^2 := by
  have hh : (reWeight r z k)^2 + (imWeight r z k)^2 = ‖((r:ℂ)/z)^k‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold reWeight imWeight
    ring
  rw [hh, ← mul_pow, norm_pow, ← mul_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

theorem cost_sum {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (S : Finset ℕ) (h : Series) :
    cost S h ‖z‖ (reWeight r z) + cost S h ‖z‖ (imWeight r z) =
      ∑ k ∈ S, (r^k * size k h)^2 := by
  unfold cost
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_pow (r^k)]
  rw [← weight_id hr hz]
  ring

theorem sum_coordinate (S : Finset ℕ) (U : ℕ → Series) (r : ℝ) (z : ℂ)
    (n : ℕ) (v : Cube n) :
    ‖∑ k ∈ S, ((r:ℂ)/z)^k * (layer n (U k) v : ℂ)‖^2 =
      layer n (combination S U (reWeight r z)) v ^ 2 +
      layer n (combination S U (imWeight r z)) v ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [layer, combination, Complex.re_sum,
    Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    reWeight, imWeight]
  simp [sq]

theorem norm_circle (S T : Finset ℕ) (U : ℕ → Series) (r : ℝ) (z : ℂ) :
    ‖onCircle S T U r z‖^2 =
      (∑ n ∈ T, (‖z‖^n * size n (combination S U (reWeight r z)))^2) +
      (∑ n ∈ T, (‖z‖^n * size n (combination S U (imWeight r z)))^2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma,
    ← Finset.sum_coe_sort T (fun n => (‖z‖^n * size n (combination S U (reWeight r z)))^2),
    ← Finset.sum_coe_sort T (fun n => (‖z‖^n * size n (combination S U (imWeight r z)))^2),
    ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  change ∑ v : Cube n.val, ‖z^n.val *
    ∑ k ∈ S, ((r:ℂ)/z)^k * (layer n.val (U k) v : ℂ)‖^2 = _
  simp only [norm_mul, norm_pow, mul_pow, sum_coordinate, size_sq, mass]
  simp only [
    _root_.mul_add, sum_add_distrib, Finset.mul_sum]

/-- The inverse bound on finite linear combinations of single-length data. -/
def CircleBound (S : Finset ℕ) (h : Series) (U : ℕ → Series) (s M : ℝ) : Prop :=
  ∀ c, AtMost s (M * Real.sqrt (cost S h s c)) (combination S U c)

variable {S : Finset ℕ} {U : ℕ → Series} {h : Series} {r M N c : ℝ}

theorem CircleBound.norm {s : ℝ} (hb : CircleBound S h U s M) (hm : 0 ≤ M)
    (hr : 0 < r) (hh : AtMost r c h) (T : Finset ℕ) (z : ℂ) (hz : z ≠ 0) (hs : ‖z‖ = s) :
    ‖onCircle S T U r z‖ ≤ M*c := by
  subst s
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm hh.nonneg), norm_circle]
  apply (add_le_add ((hb _).bound T) ((hb _).bound T)).trans
  simp only [mul_pow, Real.sq_sqrt (cost_nonneg _ _ _ _)]
  rw [← _root_.mul_add, cost_sum hr hz]
  exact mul_le_mul_of_nonneg_left (hh.bound S) (sq_nonneg _)

theorem norm_real_circle (S T : Finset ℕ) (U : ℕ → Series) (hr : 0 < r) :
    ‖onCircle S T U r (r:ℂ)‖^2 =
    ∑ n ∈ T, (r^n * size n (combination S U (fun _ => 1)))^2 := by
  have hw : reWeight r r = fun _ => 1 := by
    funext n
    simp [reWeight, hr.ne']
  have hi : imWeight r r = fun _ => 0 := by
    funext n
    simp [imWeight, hr.ne']
  have hz : combination S U (fun _ => 0) = 0 := by simp [combination]
  rw [norm_circle, hw, hi, hz]
  simp [size, abs_of_pos hr]

theorem combo_bound (hr : r ∈ Set.Icc (1.0125:ℝ) 1.01325)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hmn : 2*N ≤ M) (hh : AtMost r c h)
    (ha : CircleBound S h U 1.0125 M) (hb : CircleBound S h U 1.01325 N)
    (j : ℕ) (hj : r = radius (j+1)) :
    AtMost r (M * factor j * c) (combination S U (fun _ => 1)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hu := hh.nonneg
  have h0 := factor_pos j
  refine ⟨by positivity, fun T => ?_⟩
  rw [← norm_real_circle S T U hr0]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hL (z : ℂ) (hz : ‖z‖ = 1.0125) : ‖onCircle S T U r z‖ ≤ M*c :=
    ha.norm hm hr0 hh T z (norm_pos_iff.mp (by rw [hz]; norm_num)) hz
  have hR (z : ℂ) (hz : ‖z‖ = 1.01325) : ‖onCircle S T U r z‖ ≤ N*c :=
    hb.norm hn hr0 hh T z (norm_pos_iff.mp (by rw [hz]; norm_num)) hz
  apply (three_lines (by norm_num) (by norm_num) hr (diff_circle S T U r)
    (mul_le_mul_of_nonneg_right (by linarith) hu) hL hR).trans
  rw [hj, radius, factor, pow_add, pow_add]
  norm_num
  have hi := mul_nonneg (mul_nonneg (sub_nonneg.mpr hmn) hu)
    (by positivity : 0 ≤ (1/2:ℝ)^j)
  linarith

end
end Theory.KitaevCut.Renewal.Newton
