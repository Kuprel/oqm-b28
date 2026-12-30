import LocusMixture

/-!
# At a bulk zero the return exceeds the threshold by an exponential margin
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


theorem gain (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hl : 12*(n:ℝ)*(b-a) < b) :
    (5/6:ℝ)^n < a^(2*(n*n)) / b^(2*(n*n)) := by
  have h := one_add_mul_le_pow (a := a/b-1) (by linarith [div_pos ha hb]) (2*n)
  rw [add_sub_cancel] at h
  have hw : (5:ℝ)/6 < 1+((2*n:ℕ):ℝ)*(a/b-1) := by
    push_cast
    field_simp
    linarith only [hl]
  have he := pow_lt_pow_left₀ (hw.trans_le h) (by norm_num) hn.ne'
  rw [← pow_mul,Nat.mul_assoc,div_pow a b] at he
  exact he

theorem gain_at_zero (ht : 0 < t) (hz : bulk t = 0) (hn : 0 < n) :
    (5/6:ℝ)^n < top t n^(2*(n*n))/mass t n^(2*(n*n)) := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  have he := strict ht hz hu
  rw [signed_signal ht hu] at he
  apply gain hn (top_pos ht n) (mass_pos ht n)
  have h₁ : 6 < (3+t)^2 := by nlinarith
  rw [top,sub_sub_cancel,mass]
  nlinarith only [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg (α := ℝ) n),h₁]

theorem margin (ht : 0 < t) (hz : bulk t = 0) (hn : 0 < n) :
    (5/12:ℝ)^n < average n (parameter t) := by
  rw [average_eq ht]
  have he := (gain_at_zero ht hz hn).trans_le
    (div_le_div_of_nonneg_right (sandwich ht n (n*n)).1 (pow_pos (mass_pos ht n) _).le)
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^n)
  rw [← mul_pow,show (2:ℝ)*(5/12) = 5/6 by norm_num,← mul_div_assoc]
  exact he

theorem margin_sum (hn : 0 < n) :
    1/(4:ℝ)^n + 1/(6:ℝ)^n ≤ (5/12:ℝ)^n := by
  rw [← one_pow n (M := ℝ)]
  rw [← div_pow,← div_pow,show (5/12:ℝ) = 1/4+1/6 by norm_num]
  exact pow_add_pow_le (by norm_num) (by norm_num) hn.ne'

end
end Theory.KitaevCut.Locus
