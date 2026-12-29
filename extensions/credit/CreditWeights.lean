import Kitaev.Cut.Base

/-! Two coordinates pay for the two noise estimates. -/
set_option autoImplicit false
namespace Theory.KitaevCut
open Finset
noncomputable section

structure CreditWeights (n b : ℕ) (C : ℝ) where
  u : ℕ → ℝ
  g : ℕ → ℝ
  t : ℕ → ℝ
  r : ℕ → ℝ
  nonneg : ∀ i ≤ n, 0 ≤ u i
  g0 : ∀ i ≤ n, 0 ≤ g i
  t0 : ∀ i ≤ n, 0 ≤ t i
  small : ∀ i ≤ n, g i ≤ u i
  major : ∀ i j : ℕ, i ≤ j → j ≤ n → j ≤ i+b → u i*u j ≤ g i*g j + t i*t j
  unit : ∀ i ≤ n, r i ^ 2 + C * (g i ^ 2 + t i ^ 2) + i * u i ^ 2 = 1
  edge : ∀ i j : ℕ, i < j → j ≤ n → j ≤ i+b →
    2 ≤ 2 * (r i * r j + C * (g i * g j + t i * t j) + i * u i * u j) + ((j:ℝ)-i)*(g i*g j + t i*t j)

namespace CreditWeights
variable {n b : ℕ} {C : ℝ} (W : CreditWeights n b C)

theorem ordered {i j : ℕ} {d : ℝ} (hi : i ≤ j) (hj : j ≤ n) (h : (j:ℝ)-i ≤ d) (hd : d ≤ b) :
    2 ≤ 2*(W.r i*W.r j + C*(W.g i*W.g j + W.t i*W.t j)) + (i+j-d)*W.u i*W.u j + d*(W.g i*W.g j + W.t i*W.t j) := by
  have e : 2 ≤ 2 * (W.r i * W.r j + C * (W.g i * W.g j + W.t i * W.t j) + i * W.u i * W.u j) +
      ((j:ℝ)-i)*(W.g i*W.g j + W.t i*W.t j) := by
    rcases hi.eq_or_lt with rfl | lt
    · linarith only [W.unit i hj]
    · have jle : (j:ℝ) ≤ i+b := by linarith
      exact W.edge i j lt hj (by exact_mod_cast jle)
  have hji : (j:ℝ) ≤ i+b := by linarith
  have u := W.major i j hi hj (by exact_mod_cast hji)
  linarith only [e, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u)]

def weights {X : Type} (m : X → ℕ) (A : Fin n → X → ℝ) (o : Option (Option (Option (Fin n)))) (x : X) :=
  o.elim (W.r (m x)) fun p => p.elim (√C * W.g (m x)) fun q => q.elim (√C * W.t (m x)) fun i => W.u (m x) * A i x

variable {X : Type} {m : X → ℕ} {A : Fin n → X → ℝ}

theorem norm (hC : 0 ≤ C) (bit : ∀ i x, A i x = 0 ∨ A i x = 1)
    (size : ∀ x, m x ≤ n) (count : ∀ x, ∑ i, A i x = m x) (x : X) :
    ∑ o, W.weights m A o x ^ 2 = (1:ℝ)^2 := by
  have sq : ∀ i, A i x ^ 2 = A i x := fun i => by rcases bit i x with h | h <;> simp [h]
  simp only [weights, Fintype.sum_option, Option.elim, mul_pow, Real.sq_sqrt hC, sq, ← mul_sum, count]
  linarith only [W.unit (m x) (size x)]

theorem change (hC : 0 ≤ C) (bit : ∀ i x, A i x = 0 ∨ A i x = 1)
    (size : ∀ x, m x ≤ n) (count : ∀ x, ∑ i, A i x = m x) {x y : X}
    (few : ∑ i, |A i x - A i y| ≤ b) :
    ∑ o, (W.weights m A o x - W.weights m A o y)^2 ≤
      (W.g (m x) * W.g (m y) + W.t (m x) * W.t (m y)) * ∑ i, |A i x - A i y| := by
  let d := ∑ i, |A i x - A i y|
  have h : |(m x:ℝ) - m y| ≤ d := by
    rw [← count, ← count, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have e : 2 ≤ 2*(W.r (m x)*W.r (m y) + C*(W.g (m x)*W.g (m y) + W.t (m x)*W.t (m y))) +
      (m x + m y - d)*W.u (m x)*W.u (m y) + d*(W.g (m x)*W.g (m y) + W.t (m x)*W.t (m y)) := by
    rcases le_total (m x) (m y) with hxy | hyx
    · exact W.ordered hxy (size y) (by linarith [(abs_le.mp h).1]) few
    · have z := W.ordered hyx (size x) (le_trans (le_abs_self _) h) few
      linarith only [z]
  have overlap : (m x:ℝ) + m y - d = 2 * ∑ i, A i x * A i y := by
    rw [← count, ← count, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases bit i x with a | a <;> rcases bit i y with b | b <;> norm_num [a,b]
  rw [overlap] at e
  let w := W.weights m A
  have dot : ∑ o, w o x * w o y = W.r (m x)*W.r (m y) + C*(W.g (m x)*W.g (m y) + W.t (m x)*W.t (m y)) +
      W.u (m x)*W.u (m y) * ∑ i, A i x * A i y := by
    simp only [w, weights, Fintype.sum_option, Option.elim]
    have s : ∀ a b : ℝ, √C * a * (√C * b) = C * a * b := by
      intro a b
      linear_combination a*b*Real.sq_sqrt hC
    rw [s, s, ← add_assoc, ← add_assoc, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  have expand : ∑ o, (w o x - w o y)^2 =
      (∑ o, w o x ^ 2) + (∑ o, w o y ^ 2) - 2 * ∑ o, w o x * w o y := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [show W.weights m A = w from rfl, expand, dot]
  have hn : ∀ z, ∑ o, w o z ^ 2 = (1:ℝ)^2 := W.norm hC bit size count
  rw [hn, hn]
  change _ ≤ (W.g (m x) * W.g (m y) + W.t (m x) * W.t (m y)) * d
  linarith only [e]

end CreditWeights
end
end Theory.KitaevCut
