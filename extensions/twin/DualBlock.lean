import DualSplit
import DualInterpolate
import DualPay
import CreditBlock

/-! The billed noise on one block of 800 run starts. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Window.Dual
open Finset
noncomputable section

def debit (e : ℝ) (s b M : ℕ) (i : Fin 800) (ψ : Fin (2^M) → ℝ) : ℝ :=
  Q M (s+871*b+i-3) 3 (reward e fixed) (ext ψ)

theorem restricted {s b M : ℕ} (hs : 5 ≤ s) (i : ℕ) (ψ : Fin (2^M) → ℝ) :
    gated (s+871*b-3+i) 12 (ext ψ) = ext (fun x => emp (s+871*b+i) 12 x * ψ x) := by
  funext x
  rw [gated, show s+871*b-3+i+3 = s+871*b+i by omega, ext, ext]
  split_ifs <;> simp

theorem paid_noise {s B M : ℕ} {e C νq dν c0 c1 c2 : ℝ} {K : ℕ}
    (N : DualCert 3 1 4 K 9 12 2 e C νq dν c0 c1 c2 fixed)
    (hK : K ≤ 79) (hd : 0 ≤ dν) (he : 0 < e) (hC : 0 ≤ C)
    (hs : 5 ≤ s) (hM : s+871*B+16 = M) {b : ℕ} (hb : b < B) :
    (chain (1+e) (by linarith) M).Paid (fun (i : Fin 800) x => emp (s+871*b+i) 12 x) (debit e s b M)
      (fun x => 800*(νq + dν*blkD s B b x) + (c0+c1+c2+10*νq+dν)) C := by
  intro ψ hψ
  have e1 : (fun (k : Fin (M+1)) (x : Fin (2^M)) => ∑ i : Fin 800, |emp (s+871*b+i) 12 x - emp (s+871*b+i) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|) =
      fun (k : Fin (M+1)) (x : Fin (2^M)) => ∑ p ∈ range 800, |emp (s+871*b+p) 12 x - emp (s+871*b+p) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)| := by
    funext k x
    exact Fin.sum_univ_eq_sum_range (fun p => |emp (s+871*b+p) 12 x - emp (s+871*b+p) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|) 800
  rw [e1, N_runs (by omega)]
  have h2 := N.billed_low hd he hC (n := M) (s := s+871*b) (nr := 800) (by omega) (by omega) (by omega) (ext_nonneg hψ)
  rw [← E_ext (hg := by linarith)] at h2
  have h3 : ∀ i, s+871*b-3+i+1 = s+871*b-2+i := by intro i; omega
  have h4 : ∀ i, s+871*b-3+i = s+871*b+i-3 := by intro i; omega
  simp only [bill, h3, restricted hs, sum_sub_distrib] at h2
  simp only [h4] at h2
  apply le_trans (sub_le_iff_le_add.mp h2)
  refine le_of_eq ?_
  rw [sum_ext (fun x => 800*(νq + dν*blkD s B b x) + (c0+c1+c2+10*νq+dν))]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_comm (s := range 800), mul_sum, mul_sum, add_assoc, ← sum_add_distrib, add_comm]
    refine congrArg (fun z => z + C * (chain (1+e) (by linarith) M).E ψ) ?_
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, blk_natD hb]
    push_cast
    ring
  · exact (Fin.sum_univ_eq_sum_range (fun i => Q M (s+871*b+i-3) 3 (reward e fixed)
      (ext (fun x : Fin (2^M) => emp (s+871*b+i) 12 x * ψ x))) 800).symm

end
end Theory.KitaevCut.Window.Dual
