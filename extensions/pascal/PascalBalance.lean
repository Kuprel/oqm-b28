import PascalWalk

/-!
# A Pascal recurrence with a nonnegative loss
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Polynomial

theorem free_value (hs : 0 ≤ s) (n k : ℕ) :
    (1+s)^k * value (s/(1+s)) (free n k) = paths s n k := by
  rw [free,value_sum,Finset.mul_sum,← sum_fromAll]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [fromAll,Nat.cast_one] using moves_value hs (fun _ : Config n => 1) k x

theorem pinned_value (hs : 0 ≤ s) (n k : ℕ) :
    (1+s)^k * value (s/(1+s)) (pinned n k) = back s n k := by
  rw [pinned,value_sum,Finset.mul_sum,back]
  have hc : (fun x => (targets n x : ℝ)) = singles n := by
    funext x
    simp [singles,targets]
  apply Finset.sum_congr rfl
  intro i _
  rw [moves_value hs,hc]
  rfl

theorem cut_balance (hz : z ∈ Ioo (0:ℝ) 1) (n k : ℕ) :
    ((n+3:ℕ):ℝ) * value z (free n k) =
      (1-z) * value z (free n (k+1)) + 2^(n+2)*z^2 * value z (pinned n k) := by
  let s := z/(1-z)
  have hd : 0 < 1-z := sub_pos.mpr hz.2
  have hs : 0 ≤ s := div_nonneg hz.1.le hd.le
  have hi : 1+s = 1/(1-z) := by unfold s;field_simp;ring
  have he : s/(1+s) = z := by rw [hi];unfold s;field_simp
  have hb := balance hs n k
  rw [← free_value hs,← free_value hs n (k+1),← pinned_value hs,he,Survival.factor,pow_succ (1+s) k] at hb
  apply mul_left_cancel₀ (by positivity : ((1+s)^k * (1+s)^2) ≠ 0)
  have h₁ : (1+s)^2*(1-z) = 1+s := by rw [hi];field_simp
  have h₂ : (1+s)^2*z^2 = s^2 := by rw [← mul_pow,hi];unfold s;field_simp
  linear_combination hb - (1+s)^k * value z (free n (k+1)) * h₁ -
    2^(n+2)*(1+s)^k*value z (pinned n k)*h₂

theorem transfer (n k : ℕ) :
    C (n+3:ℕ)*free n k + X * free n (k+1) =
      free n (k+1) + C (2^(n+2) : ℕ) * (X^2 * pinned n k) := by
  apply Polynomial.map_injective (Nat.castRingHom ℝ) (by
    intro a b hab
    exact Nat.cast_injective (R := ℝ) hab)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Ioo_infinite (zero_lt_one : (0:ℝ) < 1)).mono
  intro z hz
  have h := cut_balance hz n k
  have hcast (r : ℕ) : (Nat.castRingHom ℝ) r = (r:ℝ) := rfl
  simp only [mem_ofPred_eq,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,eval_mul,eval_add,eval_pow,eval_C,eval_X,hcast]
  rw [Nat.cast_pow,Nat.cast_ofNat]
  unfold value at h
  linarith only [h]

end
end Theory.KitaevPauli.Ring.Pascal
