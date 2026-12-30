import RenewalPacking

/-!
# Total weights for mixed and quadratic products

Both input factors at the larger radius give one more estimate. Hold
the output length fixed and use the maximum of x exp(-x) via the
supporting line for the exponential.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Separator
open Finset
noncomputable section

variable {z d : ℝ}

theorem length_estimate (n : ℕ) (hz : ratio ≤ z) (hz1 : z < 1)
    (hd : 1 ≤ d^2 * (1-z^2)) :
    (↑n + 2) * (z^2)^n ≤ (0.613*d)^2 := by
  have hz0 := ratio_pos.trans_le hz
  have h0 : 0 < 1-z^2 := by nlinarith
  let x := (↑n+2)*(1-z^2)
  have hx : 0 ≤ x := by unfold x; positivity
  have h1 : x * (z^2)^(n+2) ≤ Real.exp (-1) := by
    have hu : x ≤ Real.exp (x-1) := by linarith [Real.add_one_le_exp (x-1)]
    have hv : (z^2)^(n+2) ≤ Real.exp (-x) := by
      have hv := pow_le_pow_left₀ (sq_nonneg z)
        (by linarith [Real.add_one_le_exp (z^2-1)] : z^2 ≤ Real.exp (z^2-1)) (n+2)
      rw [← Real.exp_natCast_mul, show (↑(n+2:ℕ):ℝ)*(z^2-1) = -x by unfold x; push_cast; ring] at hv
      exact hv
    refine (mul_le_mul hu hv (by positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-1) ≤ (0.613:ℝ)^2 * (z^2)^2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have h3 := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ ratio_pos.le hz 2) 2
    have h4 := mul_le_mul h3 (by linarith [Real.exp_one_gt_d9] : 2.71 ≤ Real.exp 1)
      (by norm_num) (by positivity)
    unfold ratio at h4
    linarith
  have h3 : (↑n + 2) * (z^2)^n * (1-z^2) ≤ 0.613^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (z^2)^2)
    have h := h1.trans h2
    rw [pow_add] at h
    unfold x at h
    linarith
  apply le_of_mul_le_mul_right _ h0
  refine h3.trans ?_
  rw [mul_pow, mul_assoc]
  exact le_mul_of_one_le_right (by norm_num) hd

theorem bounded_geom (m : ℕ) (hz : ratio ≤ z) (hz1 : z < 1)
    (hd : 1 ≤ d^2 * (1-z^2)) :
    ∑ i ∈ range m, (z^2)^i ≤ d^2 := by
  have hz0 := ratio_pos.trans_le hz
  apply le_of_mul_le_mul_right _ (by nlinarith : 0 < 1-z^2)
  rw [geom_sum_mul_neg]
  exact (sub_le_self _ (by positivity)).trans hd

def amount (s t : ℝ) (p : Pair) :=
  (s ^ p.1.length * t ^ p.2.length)^2 * weight (initial p.2)

theorem amount_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p : Pair) :
    0 < amount s t p :=
  mul_pos (sq_pos_of_pos (by positivity)) (weight_pos _)

theorem left_total (w : Word) (hz : ratio ≤ z) (hz1 : z < 1)
    (hd : 1 ≤ d^2 * (1-z^2)) :
    ∑ p ∈ eligible w, amount z 1 p ≤ d^2 := by
  apply le_trans _ ((packing_left w hz).trans (bounded_geom _ hz hz1 hd))
  apply le_of_eq
  simp only [amount, one_pow, mul_one, ← pow_mul]
  exact sum_congr rfl fun p _ => by rw [Nat.mul_comm]

theorem right_total (w : Word) (hz : ratio ≤ z) (hz1 : z < 1)
    (hd : 1 ≤ d^2 * (1-z^2)) :
    ∑ p ∈ eligible w, amount 1 z p ≤ d^2 := by
  apply le_trans _ ((packing_right w hz hz1.le).trans (bounded_geom _ hz hz1 hd))
  apply le_of_eq
  simp only [amount, one_pow, one_mul, ← pow_mul]
  exact sum_congr rfl fun p _ => by rw [Nat.mul_comm]

theorem both_total (w : Word) (hz : ratio ≤ z) (hz1 : z < 1)
    (hd : 1 ≤ d^2 * (1-z^2)) :
    ∑ p ∈ eligible w, amount z z p ≤ (0.613*d)^2 := by
  cases w with
  | nil =>
    have h : eligible [] = ∅ := by simp [eligible, cuts]
    rw [h, sum_empty]
    exact sq_nonneg _
  | cons i w =>
    have h := weight_total (i :: w)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have h0 : ∑ p ∈ eligible (i :: w), weight (initial p.2) ≤ ↑w.length + 2 := by linarith
    apply le_trans _ ((mul_le_mul_of_nonneg_right h0 (pow_nonneg (sq_nonneg z) w.length)).trans
      (length_estimate w.length hz hz1 hd))
    rw [Finset.sum_mul]
    refine sum_le_sum fun p hp => le_of_eq ?_
    have he := lengths hp
    rw [List.length_cons] at he
    rw [amount, ← pow_add, show p.1.length+p.2.length = w.length by omega,
      ← pow_mul, ← pow_mul, Nat.mul_comm]
    ring

end
end Theory.KitaevCut.Renewal.Separator
