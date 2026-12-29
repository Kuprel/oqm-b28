import CreditBlock
import SweepHard
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

section
variable {s B M K : ℕ} {e E c c' d0 : ℝ} {dr : ℕ → ℝ} (C : EndRamp 5 K 5 600 200 e E d0 c dr) (X : EndHard C c')

include C in
/-- The first pair has no preceding block. -/
theorem sweep_first (h5 : 5 ≤ K) (h40 : K ≤ 64) (he : 0 < e) (hE : 0 ≤ E) (hd : 0 ≤ d0) (hs : 59 ≤ s) (hs' : s ≤ 929) (hB : 1 ≤ B) (hM : s+871*B+16 = M) (φ : ℕ → ℝ) :
    ∑ x ∈ range (2^M), (E*(1 - blkD s B 0 x) - ww c d0 dr - 934*d0) * φ x^2 ≤ En (1+e) M φ := by
  have h := C.low he hE (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5 (n := M) (m₀ := s+5) (by omega) (by omega) φ
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h
  have b0 : blkD s B 0 x = (∑ j ∈ range (600+200), emp (s+5+j-5) (5+2+5) x)/((600:ℕ)+(200:ℕ)) := by
    have := blk_natD (s := s) (B := B) (b := 0) (by omega) x
    rw [Nat.cast_zero] at this
    rw [this]
    norm_num
    exact sum_congr rfl fun j _ => congrArg (fun p => emp p 12 x) (by omega)
  rw [b0, ww]
  have : (s:ℝ) ≤ 929 := by exact_mod_cast hs'
  have := mul_le_mul_of_nonneg_left this hd
  push_cast
  linarith

include C X in
/-- The rest of the chain behind an empty run of block `b`. -/
theorem sweep_cut (h5 : 5 ≤ K) (h40 : K ≤ 64) (he : 0 < e) (hE : 0 ≤ E) (_hd : 0 ≤ d0) (hs : 1 ≤ s) (hM : s+871*B+16 = M)
    (hh : E + 5*d0 ≤ ww c d0 dr - c') {b : ℕ} (hb : b < B) {i : ℕ} (hi : i < 800) {φ : ℕ → ℝ} (h0 : ∀ x, emp (s+871*b+i) 12 x = 0 → φ x = 0) :
    ∑ x ∈ range (2^M), (E*(1 - blkD s B ((b+1 : ℕ):ℤ) x) - (ww c d0 dr + 65*d0 - 13*e^2) - d0*(800-((i:ℝ)+1)) + credit e (s+871*b+i) x) * φ x^2 ≤ En (1+e) M φ := by
  set P := s+871*b+i+12 with hP
  have hPM : P ≤ M := by omega
  have k := cut_credit he (i := s+871*b+i) (r := 12) (by omega) (by norm_num) (n := M) (by omega) φ fun x hx j hj => by
    have h1 : x/2^(s+871*b+i)%2^12 = 0 := by
      by_contra H; exact hx (h0 x (ite_eq_right H))
    have := congrArg (fun z => z.testBit j) h1
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit, decide_eq_true hj, Bool.true_and] at this
    rw [add_comm]; exact this
  refine le_trans ?_ k
  have split : ∀ f : ℕ → ℝ, ∑ x ∈ range (2^M), f x = ∑ u ∈ range (2^P), ∑ y ∈ range (2^(M-P)), f (u+2^P*y) := fun f => by
    rw [← split_pow, Nat.add_sub_cancel' hPM]
  have main : ∑ x ∈ range (2^M), (E*(1 - blkD s B ((b+1 : ℕ):ℤ) x) - (ww c d0 dr + 65*d0) - d0*(800-((i:ℝ)+1))) * φ x^2 ≤
      ∑ u ∈ range (2^P), En (1+e) (M-P) (fun y => φ (u+2^P*y)) := by
    rw [split]
    refine sum_le_sum fun u hu => ?_
    have hu := mem_range.1 hu
    rcases Nat.lt_or_ge (b+1) B with h | h
    · have r := C.low he hE (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5 (n := M-P) (m₀ := 864-i) (by omega) (by omega)
        (fun y => φ (u+2^P*y))
      refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) r
      have b0 : blkD s B ((b+1 : ℕ):ℤ) (u+2^P*y) = (∑ j ∈ range (600+200), emp (864-i+j-5) (5+2+5) y)/((600:ℕ)+(200:ℕ)) := by
        rw [blk_natD h]
        norm_num
        refine sum_congr rfl fun j _ => ?_
        rw [show s+871*(b+1)+j = P+(864-i+j-5) by omega]
        exact emp_shift hu
      rw [b0, ww]
      have : ((864-i : ℕ):ℝ) = 864-i := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [this]
      push_cast
      linarith
    · have r := X.low (by norm_num) (n := M-P) (by omega) (fun y => φ (u+2^P*y))
      refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) r
      have b0 : blkD s B ((b+1 : ℕ):ℤ) (u+2^P*y) = 0 := by
        rw [blkD, ite_eq_right (by omega), ite_eq_right (by omega)]
      have : ((M-P : ℕ):ℝ) = 875-i := by
        rw [show M-P = 875-i by omega, Nat.cast_sub (by omega)]; norm_num
      rw [b0, this]
      push_cast
      linarith [mul_nonneg _hd (sq_nonneg e), sq_nonneg e]
  have a : ∑ x ∈ range (2^M), (E*(1 - blkD s B ((b+1 : ℕ):ℤ) x) - (ww c d0 dr + 65*d0 - 13*e^2) - d0*(800-((i:ℝ)+1)) + credit e (s+871*b+i) x) * φ x^2 =
      ∑ x ∈ range (2^M), (E*(1 - blkD s B ((b+1 : ℕ):ℤ) x) - (ww c d0 dr + 65*d0) - d0*(800-((i:ℝ)+1))) * φ x^2 + ((12:ℕ)+1)*e^2 * ∑ x ∈ range (2^M), φ x^2 + ∑ x ∈ range (2^M), credit e (s+871*b+i) x * φ x^2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by push_cast; ring
  rw [a]
  linarith

include X in
/-- Chains without blocks. -/
theorem sweep_short (hd : 0 ≤ d0) {κ : ℝ} (hκ : κ ≤ -c' - 1000*d0) {n : ℕ} (h6 : 6 ≤ n) (hn : n ≤ 1000) (φ : ℕ → ℝ) :
    κ * ∑ x ∈ range (2^n), φ x^2 ≤ En (1+e) n φ := by
  refine le_trans ?_ (X.low (by norm_num) (n := n) h6 φ)
  rw [mul_sum]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have : (n:ℝ) ≤ 1000 := by exact_mod_cast hn
  have := mul_le_mul_of_nonneg_left this hd
  push_cast
  linarith
end

end
end Theory.KitaevCut.Window
