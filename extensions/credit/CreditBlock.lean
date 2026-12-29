import DepthCut
import CreditNoise

/-! The energy and noise inequalities use the same sum over run starts. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

section
variable {s B M K : ℕ} {e E c c' d0 : ℝ} {dr : ℕ → ℝ} (C : RampCert 5 K 5 600 200 e E d0 c dr) (X : HardCert C c')

include C X in
/-- The rest of the chain behind an empty run of block `b`. -/
theorem credit_pair (h5 : 5 ≤ K) (h40 : K ≤ 64) (he : 0 < e) (hE : 0 ≤ E) (_hd : 0 ≤ d0) (hs : 1 ≤ s) (hM : s+871*B+16 = M)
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

end

theorem credit_noise {s B M : ℕ} {e C νq dν c0 c1 c2 : ℝ} {K : ℕ} (N : NoiseCert 3 1 4 K 9 12 2 e C νq dν c0 c1 c2) (strong : ∀ x < 2^(12+3), ∀ y < 2^(12+3),
      touch (1+e) 12 x y + surcharge e 12 x y ≤ N.T x y)
    (hK : K ≤ 79) (he : 0 < e) (hC : 0 ≤ C)
    (hs : 4 ≤ s) (hM : s+871*B+16 = M) {b : ℕ} (hb : b < B) :
    (chain (1+e) (by linarith) M).Noise (fun k x => ∑ i : Fin 800, |emp (s+871*b+i) 12 x - emp (s+871*b+i) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|)
      (fun x => 800*(νq + (dν-5)*blkD s B b x) + (c0+c1+c2+9*νq) +
        ∑ i : Fin 800, credit e (s+871*b+i) x * emp (s+871*b+i) 12 x) C := by
  intro ψ hψ
  have e1 : (fun (k : Fin (M+1)) (x : Fin (2^M)) => ∑ i : Fin 800, |emp (s+871*b+i) 12 x - emp (s+871*b+i) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|) =
      fun (k : Fin (M+1)) (x : Fin (2^M)) => ∑ p ∈ range 800, |emp (s+871*b+p) 12 x - emp (s+871*b+p) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)| := by
    funext k x
    exact Fin.sum_univ_eq_sum_range (fun p => |emp (s+871*b+p) 12 x - emp (s+871*b+p) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|) 800
  rw [e1, N_runs (by omega)]
  have h2 := N.billed_low strong he hC (n := M) (s := s+871*b) (nr := 800) (by omega) (by omega) (by omega) (ext_nonneg hψ)
  rw [← E_ext (hg := by linarith)] at h2
  simp only [billed, sum_add_distrib] at h2
  apply le_trans (le_sub_iff_add_le.mpr h2)
  refine le_of_eq ?_
  rw [sum_ext (fun x => 800*(νq + (dν-5)*blkD s B b x) + (c0+c1+c2+9*νq) +
        ∑ i : Fin 800, credit e (s+871*b+i) x * emp (s+871*b+i) 12 x)]
  rw [sum_comm (s := range 800), sum_comm (s := range 800), mul_sum, mul_sum]
  rw [add_assoc, ← sum_add_distrib, add_sub_assoc, ← sum_sub_distrib, add_comm]
  refine congrArg (fun z => z + C * (chain (1+e) (by linarith) M).E ψ) ?_
  refine sum_congr rfl fun x _ => ?_
  rw [blk_natD hb, Fin.sum_univ_eq_sum_range (fun i => credit e (s+871*b+i) x * emp (s+871*b+i) 12 x)]
  have h : ∀ i, s+871*b-2+i+2 = s+871*b+i := by intro i; omega
  simp only [h, sub_mul, sum_sub_distrib, ← mul_sum, ← sum_mul]
  push_cast
  ring

end
end Theory.KitaevCut.Window
