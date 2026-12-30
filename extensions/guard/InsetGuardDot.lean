import InsetGuardCore

/-!
# Signed dot products with 280-bit digits

The no-carry argument is adapted from Kitaev.Packing. The larger
radix accommodates products formed using the exact transition data.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.Guard
open Finset

section
variable {b s n : ℕ}

theorem unpack (x b n : ℕ) :
    x % b^n = ∑ i ∈ range n, b^i * (x / b^i % b) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Nat.mod_pow_succ, ih, sum_range_succ]

private theorem carry (y : ℕ) (hb : 0 < b)
    (hy : ∀ i < n, y / b^i % b < s) (k : ℕ) (hk : k ≤ n) :
    y % b^k * b ≤ b^k * s := by
  cases k with
  | zero => simp [Nat.mod_one]
  | succ k =>
    rw [Nat.mod_pow_succ, pow_succ, mul_right_comm (b^k) b]
    apply Nat.mul_le_mul_right
    calc
      _ ≤ b^k + b^k * (y / b^k % b) := Nat.add_le_add_right
        (Nat.mod_lt y (by positivity)).le _
      _ = b^k * (y / b^k % b + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hy k (by omega))

private theorem middle (x y : ℕ) (hb : 0 < b)
    (hd : (n+1)*s*s < b)
    (hx : ∀ i < n+1, x / b^i % b < s)
    (hy : ∀ i < n+1, y / b^i % b < s) :
    x*y / b^n % b = ∑ i ∈ range (n+1), (x / b^i % b) * (y / b^(n-i) % b) := by
  let lo (i : ℕ) := b^i * (x / b^i % b) * (y % b^(n-i))
  let mi (i : ℕ) := (x / b^i % b) * (y / b^(n-i) % b)
  let hi (i : ℕ) := (x / b^i % b) * (y / b^(n-i) / b)
  let r := range (n+1)
  have part (i : ℕ) (h : i ∈ r) :
      b^i * (x / b^i % b) * y = lo i + b^n * (mi i + b * hi i) := by
    have he : b^n = b^i * b^(n-i) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.mp h))]
    dsimp [lo, mi, hi]
    rw [he, ← mul_assoc b (x / b^i % b), mul_comm b (x / b^i % b),
      mul_assoc (x / b^i % b) b, ← _root_.mul_add, Nat.mod_add_div]
    rw [show b^i * b^(n-i) * (x / b^i % b * (y / b^(n-i))) =
        b^i * (x / b^i % b) * (b^(n-i) * (y / b^(n-i))) by ring,
        ← _root_.mul_add, Nat.mod_add_div]
  have hlo : ∑ i ∈ r, lo i < b^n := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le b)
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ r, b^n * s * s := by
        apply sum_le_sum
        intro i h
        have h' := mem_range.mp h
        have he : b^i * b^(n-i) = b^n := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ h')]
        calc
          _ = b^i * (y % b^(n-i) * b) * (x / b^i % b) := by unfold lo; ring
          _ ≤ b^i * (b^(n-i) * s) * s :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (carry y hb hy (n-i) (by omega))) (hx i h').le
          _ = _ := by rw [← mul_assoc, he]
      _ = b^n * ((n+1)*s*s) := by simp only [r, sum_const, card_range, smul_eq_mul]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hd (by positivity)
  have hmi : ∑ i ∈ r, mi i < b := by
    refine lt_of_le_of_lt ?_ hd
    have h := sum_le_card_nsmul r mi (s*s) fun i hi' =>
      Nat.mul_le_mul (hx i (mem_range.mp hi')).le (hy (n-i) (by omega)).le
    simpa only [r, card_range, smul_eq_mul, mul_assoc] using h
  have decomp : x*y = (∑ i ∈ r, lo i) +
      b^n * ((∑ i ∈ r, mi i) + b * ((∑ i ∈ r, hi i) + x / b^(n+1)*y)) := by
    have h : (x % b^(n+1))*y = (∑ i ∈ r, lo i) +
        b^n * ((∑ i ∈ r, mi i) + b * ∑ i ∈ r, hi i) := by
      rw [unpack, sum_mul]
      have hu := sum_congr (s₁ := r) rfl part
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum] at hu
      exact hu
    calc
      x*y = x % b^(n+1)*y + b^(n+1) * (x / b^(n+1)) * y := by
        rw [← _root_.add_mul, Nat.mod_add_div]
      _ = _ := by rw [h, pow_succ]; ring
  rw [decomp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmi]

private theorem digitsum (x : ℕ) (hb : 1 < b) (hd : n*s < b-1)
    (hx : ∀ i < n, x / b^i % b < s) :
    x % b^n % (b-1) = ∑ i ∈ range n, x / b^i % b := by
  have h₁ : b ≡ 1 [MOD b-1] := by
    symm
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
  have h₂ : (∑ i ∈ range n, b^i * (x / b^i % b)) ≡
      (∑ i ∈ range n, x / b^i % b) [MOD b-1] := by
    refine Nat.ModEq.sum fun i _ => ?_
    simpa only [one_pow, one_mul] using (h₁.pow i).mul (Nat.ModEq.refl (x / b^i % b))
  have h₃ : ∑ i ∈ range n, x / b^i % b < b-1 := by
    apply lt_of_le_of_lt _ hd
    simpa only [card_range, smul_eq_mul] using sum_le_card_nsmul
      (range n) (fun i => x / b^i % b) s fun i h => (hx i (mem_range.mp h)).le
  rw [unpack, show _ = _ from (h₂ : _ % _ = _ % _), Nat.mod_eq_of_lt h₃]

end

theorem digit_eq (x k : ℕ) : digit x k = x / radix^k % radix := by
  rw [digit, Nat.shiftRight_eq_div_pow, pow_mul, show 2^280 = radix by decide]

theorem sumDigits_eq {d x : ℕ} (hd : d ≤ 2048) (hx : ∀ j < d, digit x j < 2*bias) :
    sumDigits d x = ∑ j ∈ range d, digit x j := by
  simp only [digit_eq] at hx ⊢
  exact digitsum x (by decide)
    (lt_of_le_of_lt (Nat.mul_le_mul_right (2*bias) hd) (by decide)) hx

theorem dot_eq {d x y : ℕ} (hd : 0 < d) (hu : d ≤ 2048)
    (hx : ∀ j < d, digit x j < 2*bias) (hy : ∀ j < d, digit y j < 2*bias) :
    dot d x y = ∑ j ∈ range d, elem x j * elem y (d-1-j) := by
  have hp : digit (x*y) (d-1) = ∑ j ∈ range d, digit x j * digit y (d-1-j) := by
    simp only [digit_eq] at hx hy ⊢
    cases d with
    | zero => omega
    | succ n =>
      exact middle x y (by decide)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)) (by decide)) hx hy
  rw [dot, hp, sumDigits_eq hu hx, sumDigits_eq hu hy, ← sum_range_reflect (digit y) d]
  have h : (d : ℤ) * (bias : ℤ) * (bias : ℤ) = ∑ _j ∈ range d, (bias : ℤ) * (bias : ℤ) := by
    simp [mul_assoc]
  rw [h]
  push_cast
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold elem; ring

end Theory.KitaevCut.Inset.Machine.Guard
