import Kitaev.Cut.Cut

/-! An empty run also gives an energy contribution on the two preceding sites. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
variable {n : ℕ}

/-- The extra diagonal term for a run starting at site i. -/
def credit (e : ℝ) (i x : ℕ) : ℝ :=
  2*(1+e)*(1-sl x i) + 2*e*(1-sl x (i-1))

theorem credit_nn {e : ℝ} (he : 0 ≤ e) (i x : ℕ) : 0 ≤ credit e i x := by
  unfold credit
  have h₁ := sub_nonneg.mpr (sl_le x i)
  have h₂ := sub_nonneg.mpr (sl_le x (i-1))
  positivity

/-- Splitting at a run with all diagonal terms included. -/
theorem cut_credit {e : ℝ} (_he : 0 < e) {i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (hn : i+r ≤ n) (φ : ℕ → ℝ)
    (h0 : ∀ x, φ x ≠ 0 → ∀ j < r, x.testBit (i+j) = false) :
    ∑ u ∈ range (2^(i+r)), En (1+e) (n-(i+r)) (fun y => φ (u+2^(i+r)*y)) + (r+1)*e^2 * ∑ x ∈ range (2^n), φ x^2 +
      ∑ x ∈ range (2^n), credit e i x * φ x^2 ≤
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
  -- the left part
  have left : e^2 * ∑ x ∈ range (2^n), φ x^2 + ∑ x ∈ range (2^n), 2*e*(1-sl x (i-1))*φ x^2 ≤ ∑ k ∈ range (i-1), hh (1+e) n k φ + hh (1+e) n (i-1) φ := by
    have s := soft_left (g := 1+e) (n := n) (c := i-1) (by omega) (Λ := 1) Sy.one (fun _ _ => Commute.one_left _)
      (fun _ _ => Commute.one_left _) φ
    rw [hh_dead φ (dead (i-1) (by omega) (by omega))]
    have t : ∑ x ∈ range (2^n), (e^2 * φ x^2 + 2*e*(1-sl x (i-1))*φ x^2 + (φ x^2 + φ x^2 - 2*(sl x (i-1) * φ x * φ x))) ≤
        ∑ x ∈ range (2^n), (1+e - sl x (i-1))^2 * φ x^2 := by
      refine sum_le_sum fun x _ => ?_
      rcases sl_sq x (i-1) with h | h <;> rw [h] <;> exact le_of_eq (by ring)
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at t
    have s : 0 ≤ ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range (i-1), hh (1+e) n k φ + ∑ x ∈ range (2^n), φ x^2 -
        2 * ∑ x ∈ range (2^n), sl x (i-1) * φ x * φ x := s
    linarith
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
  simp only [credit, add_mul, sum_add_distrib]
  linarith only [mid, left]

end
end Theory.KitaevCut.Window
