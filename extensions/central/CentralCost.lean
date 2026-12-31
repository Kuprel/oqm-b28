import CentralReverse
import CentralPeak

/-!
# A uniform estimate for the cost of rounding the number of marks
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem rounded_square (hu : |b| ≤ 1) (h : a^2 ≤ c) :
    (b-a)^2 ≤ 21/20*c + 21 := by
  have h2 : b^2 ≤ 1 := by nlinarith only [sq_abs b,mul_self_le_mul_self (abs_nonneg b) hu]
  nlinarith only [sq_nonneg (a+20*b),h2,h]

theorem rounding_cost (hN : 3 ≤ s) (hx : x ∈ Ioo (0:ℝ) 1)
    (hx' : x ≤ 1/12) (hl : 27*s < z) (h1 : z ≤ (2*K+1)*x)
    (h2 : (2*K+1)*x ≤ z+1) (hi : 5*y ≤ K)
    (hd : (y-(K+y)*x)^2 ≤ 6*s*((2*K+1)*x)) :
    (z-y-(K-y)*x)^2 ≤ 18*s*((K-y)*x*(1-x)) := by
  have hs : 0 < s := by linarith
  have hx0 := hx.1
  have hu : |z-2*K*x| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have ha := rounded_square hu hd
  have hg : 12*s ≤ K*x := by linarith
  have hc : (18:ℝ)*s*(4*K/5*x*(9/10)) ≤ 18*s*((K-y)*x*(1-x)) := by
    have hk : 0 < K := pos_of_mul_pos_left (by linarith : 0 < K*x) hx.1.le
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hx.1.le) (by linarith)
        (by norm_num) (mul_nonneg (by linarith) hx.1.le)) (by positivity)
  apply le_trans _ hc
  have h3 := mul_le_mul_of_nonneg_left hg hs.le
  have h4 := mul_le_mul_of_nonneg_left hx' hs.le
  nlinarith only [ha,h3,h4,hN,sq_nonneg (s-3)]

theorem rounded_prob (hN : 3 ≤ N) (hx : x ∈ Ioo (0:ℝ) 1)
    (hx' : x ≤ 1/12) (hl : 27*N < j) (hj : j < k)
    (h1 : (j:ℝ) ≤ (2*(k:ℝ)+1)*x) (h2 : (2*(k:ℝ)+1)*x ≤ j+1)
    (hi : i ≤ j) (hi' : 5*i ≤ k)
    (hd : offset i k x ^ 2 ≤ 6*(N:ℝ)*((2*(k:ℝ)+1)*x)) :
    1 ≤ (((k-i:ℕ):ℝ)+1) * (prob (k-i) (j-i) x * exp (18*(N:ℝ))) := by
  apply prob_floor hx (by omega)
  rw [Nat.cast_sub hi,Nat.cast_sub (hi.trans hj.le)]
  exact rounding_cost (by exact_mod_cast hN) hx hx' (by exact_mod_cast hl) h1 h2
    (by exact_mod_cast hi') hd

end
end Theory.KitaevPauli.Ring.Central
