import SurvivalCount

/-!
# A test with one inequality per pair of adjacent coefficients

After normalization, the sign of the derivative is governed by
2k P - (1+X) P'. Multiplying by 1+X avoids any degree-dependent
division, including at k = 0.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevPauli.Ring.Survival
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k : ℕ} {a b r s t c d p K x y α β : ℝ}

open Polynomial

def Adjacent (n k : ℕ) : Prop :=
  ∀ j < k, (j+1)*count n k (j+1) ≤ (2*k-j)*count n k j

def difference (p : ℝ[X]) (d : ℕ) : ℝ[X] :=
  C (d:ℝ)*p - (1+X)*derivative p

theorem shift_coeff (p : ℝ[X]) (j : ℕ) :
    (X * derivative p).coeff j = j * p.coeff j := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem difference_coeff (p : ℝ[X]) (d j : ℕ) : (difference p d).coeff j =
    d*p.coeff j - ((j+1:ℝ)*p.coeff (j+1)+j*p.coeff j) := by
  rw [difference, add_mul, one_mul, coeff_sub, coeff_C_mul, coeff_add, shift_coeff,
    coeff_derivative]
  ring

theorem Adjacent.extended (h : Adjacent n k) (j : ℕ) :
    (j+1)*count n k (j+1) + j*count n k j ≤ 2*k*count n k j := by
  rcases lt_trichotomy j k with hj|hj|hj
  · have he := h j hj
    have hl : 2*k-j+j = 2*k := by omega
    have ht := Nat.add_le_add_right he (j*count n k j)
    rwa [← add_mul,hl] at ht
  · subst j
    rw [count_zero n (Nat.lt_succ_self k),mul_zero,zero_add]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [count_zero n hj,count_zero n (show k < j+1 by omega)]
  simp

def realPoly (n k : ℕ) : ℝ[X] := (polynomial n k).map (Nat.castRingHom ℝ)

theorem Adjacent.coeff (h : Adjacent n k) (j : ℕ) :
    0 ≤ (difference (realPoly n k) (2*k)).coeff j := by
  rw [difference_coeff,sub_nonneg]
  simp only [realPoly,coeff_map]
  change ((j:ℝ)+1)*(count n k (j+1):ℝ) + (j:ℝ)*(count n k j:ℝ) ≤
    ((2*k:ℕ):ℝ) * (count n k j:ℝ)
  have ht := h.extended j
  have hc := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hc ⊢
  exact hc

theorem Adjacent.slope (h : Adjacent n k) (hs : 0 ≤ s) :
    (1+s) * eval s (derivative (realPoly n k)) ≤ ((2*k:ℕ):ℝ) * eval s (realPoly n k) := by
  have hi : 0 ≤ eval s (difference (realPoly n k) (2*k)) := by
    rw [eval_eq_sum]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (h.coeff j) (pow_nonneg hs _)
  rwa [difference,eval_sub,eval_mul,eval_mul,eval_C,eval_add,eval_one,eval_X,sub_nonneg] at hi

theorem order_of_slope {p : ℝ[X]} {d : ℕ}
    (h : ∀ s : ℝ, 0 ≤ s → (1+s) * eval s (derivative p) ≤ d * eval s p) :
    AntitoneOn (fun s => eval s p / (1+s)^d) (Ioi (0:ℝ)) := by
  have he (s : ℝ) (hs : 0 < s) := (p.hasDerivAt s).div
    (((hasDerivAt_id' s).const_add 1).pow d) (by change (1+s)^d ≠ 0; positivity)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun s hs => (he s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (he s (interior_subset hs)).differentiableAt.differentiableWithinAt
  intro s hs
  have hp : 0 < s := interior_subset hs
  change deriv ((fun t => eval t p) / (fun t : ℝ => 1+t)^d) s ≤ 0
  rw [(he s hp).deriv]
  simp only [Pi.pow_apply]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  cases d with
  | zero => simpa using nonpos_of_mul_nonpos_right (by simpa using h s hp.le :
      (1+s) * eval s (derivative p) ≤ 0) (by positivity : 0 < 1+s)
  | succ d =>
    have hl := mul_le_mul_of_nonneg_right (h s hp.le) (by positivity : 0 ≤ (1+s)^d)
    simp only [Nat.add_sub_cancel, mul_one, pow_succ]
    linarith only [hl]

theorem normalized (α : ℝ) (n k : ℕ) : mass α n k =
    (eval (parameter α) (realPoly n k) / (1+parameter α)^(2*k)) / ((n+3:ℕ):ℝ)^k := by
  change _ = (value _ (polynomial _ _) / _) / _
  rw [polynomial_value,mass,factor,mul_pow,pow_mul,div_div,mul_comm _ (((n+3:ℕ):ℝ)^k)]

theorem Adjacent.compare (h : Adjacent n k)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2)) (hab : α < β) :
    mass α n k ≤ mass β n k := by
  rw [normalized,normalized]
  exact div_le_div_of_nonneg_right
    (order_of_slope (fun _ hs => h.slope hs) (parameter_pos hb)
      (parameter_pos ha) (parameter_order ha hab)) (by positivity)

end
end Theory.KitaevPauli.Ring.Survival
