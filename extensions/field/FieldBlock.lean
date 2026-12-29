import CreditBlock
import FieldInterpolate

/-! The cost of the flips at one block. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem field_noise {s B M : ℕ} {e C νq dν c0 c1 c2 : ℝ} {K : ℕ} (N : FieldCert 3 1 4 K 9 12 2 e C νq dν c0 c1 c2) (strong : ∀ x < 2^(12+3), ∀ y < 2^(12+3),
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
