import LaneLinearity

/-!
# No carries between adjacent lanes in the two endpoint products
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def bias : ℕ := 2^63

theorem row_bound {a d : ℤ} (ha : |a| ≤ 174) (hd : |d| ≤ 1000)
    (n : ℕ) (x : Cube n → ℤ) (hx : ∀ i, |x i| ≤ 10000000000000) (i : Cube n) :
    |applyInt a d n x i| ≤ (n+1:ℤ) * 21740000000000000 := by
  have h₁ {z : ℤ} (hz : |z| ≤ 10000000000000) :
      |a*z| ≤ 1740000000000000 := by
    rw [abs_mul]
    exact mul_le_mul ha hz (abs_nonneg _) (by norm_num)
  have h₂ {z : ℤ} (hz : |z| ≤ 10000000000000) :
      |2*d*z| ≤ 20000000000000000 := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (show |(2:ℤ)| ≤ 2 by norm_num) hd (abs_nonneg _)
      (by norm_num)) hz (abs_nonneg _) (by norm_num)
  induction n with
  | zero =>
    erw [applyInt]
    exact (h₁ (hx i)).trans (by norm_num)
  | succ n ih =>
    cases i with
    | inl i =>
      erw [applyInt]
      apply (abs_add_le _ _).trans
      have h := add_le_add (ih (fun j => x (.inl j)) (fun j => hx (.inl j)) i) (h₁ (hx (.inr i)))
      exact h.trans (by push_cast;linarith)
    | inr i =>
      erw [applyInt]
      refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      have h := add_le_add (add_le_add (h₁ (hx (.inl i)))
        (ih (fun j => x (.inr j)) (fun j => hx (.inr j)) i)) (h₂ (hx (.inr (flipHead n i))))
      exact h.trans (by push_cast;linarith)

theorem shifted {a d : ℤ} (ha : |a| ≤ 174) (hd : |d| ≤ 1000)
    (hn : n ≤ 255) (x : Cube n → ℤ)
    (hx : ∀ i, |x i| ≤ 10000000000000) (i : Cube n) :
    0 ≤ (bias:ℤ) + applyInt a d n x i ∧ (bias:ℤ) + applyInt a d n x i < radix := by
  have H := abs_le.mp (row_bound ha hd n x hx i)
  change 0 ≤ 9223372036854775808 + _ ∧ 9223372036854775808 + _ < 18446744073709551616
  omega

end
end Theory.KitaevCut.Lane
