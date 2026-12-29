import DualReward
import CreditCut

/-! Splitting at an empty run leaves a quadratic form on the three preceding bits. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Dual
open Finset
noncomputable section

variable {n c : ℕ}

theorem Q_rem {e : ℝ} (hc : c+3 ≤ n) (φ : ℕ → ℝ)
    (dead : ∀ x < 2^n, φ x ≠ 0 → φ (x ^^^ msk n (c+2)) = 0) :
    Q n c 3 (remDiag e) φ =
      hh (1+e) n (c+2) φ + (∑ x ∈ range (2^n), 2*(1+e)*(1-sl x (c+3))*φ x^2) -
      (e^2+1)*∑ x ∈ range (2^n), φ x^2 := by
  rw [hh_dead φ dead, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, split3 hc, Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  have hu := mem_range.1 hu
  have hx := mem_range.1 hx
  have a : ∀ j < 3, sl (u+2^c*(x+2^3*v)) (c+(j+1)) = sgnb x j := by
    intro j hj
    rw [sl, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show c+(j+1)-1 = c+j by omega,
      sgnb, sgnb, bit_mid hu hx hj]
  simp only [remDiag, ite_mul, zero_mul, sum_ite_eq, mem_range, hx, ite_true]
  rw [a 1 (by decide), a 2 (by decide)]
  ring

theorem before {e : ℝ} {i : ℕ} (hi : 3 ≤ i) (hn : i ≤ n)
    {V : Mat} (h : Twist V) (φ : ℕ → ℝ)
    (dead : ∀ x < 2^n, φ x ≠ 0 → φ (x ^^^ msk n (i-1)) = 0) :
    Q n (i-3) 3 (reward e V) φ + e^2 * ∑ x ∈ range (2^n), φ x^2 ≤
      ∑ k ∈ range (i-1), hh (1+e) n k φ + hh (1+e) n (i-1) φ +
      ∑ x ∈ range (2^n), 2*(1+e)*(1-sl x i)*φ x^2 := by
  have hc : i-3+3 ≤ n := by omega
  have a := left_win (g := 1+e) hc (twist_end e h) φ
  have d : ∀ x < 2^n, φ x ≠ 0 → φ (x ^^^ msk n (i-3+2)) = 0 := by
    rw [show i-3+2 = i-1 by omega]
    exact dead
  have b := Q_rem (e := e) hc φ d
  rw [show i-3+3 = i by omega, show i-3+2 = i-1 by omega] at b
  have s : ∑ k ∈ range (i-1), hh (1+e) n k φ =
      ∑ k ∈ range (i-3+1), hh (1+e) n k φ + hh (1+e) n (i-3+1) φ := by
    rw [← sum_range_succ, show i-3+1+1 = i-1 by omega]
  rw [s, Q_reward e V hc]
  linarith only [a, b]

/-- Splitting at a run with a correction on two bits. -/
theorem cut_reward {e : ℝ} (_he : 0 < e) {i r : ℕ} (hi : 3 ≤ i) {V : Mat} (hv : Twist V) (hr : 1 ≤ r) (hn : i+r ≤ n) (φ : ℕ → ℝ)
    (h0 : ∀ x, φ x ≠ 0 → ∀ j < r, x.testBit (i+j) = false) :
    ∑ u ∈ range (2^(i+r)), En (1+e) (n-(i+r)) (fun y => φ (u+2^(i+r)*y)) + (r+1)*e^2 * ∑ x ∈ range (2^n), φ x^2 +
      Q n (i-3) 3 (reward e V) φ ≤
      En (1+e) n φ := by
  -- bonds that touch the run
  have dead : ∀ k, i ≤ k+1 → k < i+r → ∀ x < 2^n, φ x ≠ 0 → φ (x ^^^ msk n k) = 0 := by
    intro k k1 k2 x hx f
    by_contra f2
    -- site `max k i` belongs to the run and is flipped
    obtain ⟨j, hj, hjk⟩ : ∃ j < r, i+j = k ∨ i+j = k+1 := by
      by_cases c : i ≤ k
      · exact ⟨k-i, by omega, Or.inl (by omega)⟩
      · exact ⟨0, by omega, Or.inr (by omega)⟩
    have a := h0 _ f2 j hj
    rw [Nat.testBit_xor, h0 _ f j hj, msk, Nat.testBit_mod_two_pow, three_bit, decide_eq_true (by omega : i+j < n),
      decide_eq_true hjk] at a
    simp at a
  have one : ∀ k, i+1 ≤ k → k ≤ i+r → ∀ x, φ x ≠ 0 → sl x k = 1 := by
    intro k k1 k2 x f
    rw [sl, ite_eq_right (by omega), sgnb]
    have := h0 x f (k-1-i) (by omega)
    rw [show i+(k-1-i) = k-1 by omega] at this
    rw [this]; rfl
  have left := before (e := e) hi (show i ≤ n by omega) hv φ (dead (i-1) (by omega) (by omega))
  -- the run itself
  have mid : r*e^2 * ∑ x ∈ range (2^n), φ x^2 + ∑ x ∈ range (2^n), 2*(1+e)*(1-sl x i)*φ x^2 =
      ∑ k ∈ range r, hh (1+e) n (i+k) φ := by
    have exactSum : ∀ k ∈ range r, hh (1+e) n (i+k) φ =
        e^2 * ∑ x ∈ range (2^n), φ x^2 +
        if k = 0 then ∑ x ∈ range (2^n), 2*(1+e)*(1-sl x i)*φ x^2 else 0 := by
      intro k hk
      have hk := mem_range.1 hk
      rw [hh_dead φ (dead (i+k) (by omega) (by omega)), mul_sum]
      split_ifs with h
      · subst k
        rw [← sum_add_distrib, add_zero]
        refine sum_congr rfl fun x _ => ?_
        rcases sl_sq x i with a | a <;> rw [a] <;> ring
      · rw [add_zero]
        refine sum_congr rfl fun x _ => ?_
        by_cases hφ : φ x = 0
        · simp [hφ]
        rw [one _ (by omega) (by omega) _ hφ]
        ring
    rw [sum_congr rfl exactSum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_ite_eq' _ 0, ite_eq_left (mem_range.mpr (show 0 < r by omega))]
    ring
  -- the right part
  have right : ∑ k ∈ range (n-(i+r)+1), hh (1+e) n (i+r+k) φ =
      ∑ u ∈ range (2^(i+r)), ∑ k ∈ range (n-(i+r)+1), hh (1+e) (n-(i+r)) k (fun y => φ (u+2^(i+r)*y)) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => hh_split hn φ fun _ u _ y _ f => one (i+r) (by omega) le_rfl _ f
  have norm : ∑ x ∈ range (2^n), φ x^2 = ∑ u ∈ range (2^(i+r)), ∑ y ∈ range (2^(n-(i+r))), φ (u+2^(i+r)*y)^2 := by
    conv_lhs => rw [show n = i+r+(n-(i+r)) by omega, split_pow]
  have all : ∑ k ∈ range (n+1), hh (1+e) n k φ = ∑ k ∈ range (i-1), hh (1+e) n k φ + hh (1+e) n (i-1) φ +
      ∑ k ∈ range r, hh (1+e) n (i+k) φ + ∑ k ∈ range (n-(i+r)+1), hh (1+e) n (i+r+k) φ := by
    rw [show n+1 = (i-1+1)+r+(n-(i+r)+1) by omega, sum_range_add, sum_range_add, sum_range_succ, show i-1+1 = i by omega]
  simp only [En, sum_add_distrib]
  rw [← norm, ← right, all]
  linarith only [mid, left]

end
end Theory.KitaevCut.Window.Dual
