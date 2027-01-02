import TiltedReturnsReturn

/-! Remove the discount and bound the cost of the missing ordinary steps. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.TiltedReturns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

theorem marked_weight (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : k*(a-b)^2 ≤ 1)
    (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    (∑ m ∈ Finset.range k, extra a b n m / scaleAt a b ^ m) ≤
      8002*amount k a b*(n+3:ℝ)^2 := by
  have h0 := scale_one ha hb
  have hh : 0 < scaleAt a b := by linarith
  have hp (m : ℕ) (hm : m ∈ Finset.range k) :
      extra a b n m / scaleAt a b ^ m ≤ 2*(disc k a b ^m*extra a b n m) := by
    have ht' := damp_cost hk (Finset.mem_range.mp hm).le
    rw [disc,div_pow,div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right ht' (extra_nn ha hb n m)]) (by positivity)
  have h := Finset.sum_le_sum hp
  rw [← Finset.mul_sum] at h
  linarith only [h,weighted_extra hk ha hb he hn ht]

theorem missing_factor (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    1 - 1 / scaleAt a b ^ m ≤ (m:ℝ)*(a+b) := by
  have h0 := scale_one ha hb
  have hh : 0 < scaleAt a b := by linarith
  have h1 : scaleAt a b - 1 ≤ (a+b)*scaleAt a b := by
    rw [scaleAt]
    linarith only [show 0 ≤ a^2+b^2+a*b+a^2*b+a*b^2 by positivity]
  have h2 : 1 - 1/scaleAt a b ≤ a+b := by
    rw [sub_le_comm,le_div_iff₀ hh]
    linarith only [h1]
  have h3 := one_add_mul_le_pow
    (show -2 ≤ 1/scaleAt a b-1 by linarith [show 0 < 1/scaleAt a b by positivity]) m
  rw [add_sub_cancel,div_pow,one_pow] at h3
  linarith only [h3,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) m)]

theorem ordinary_weight (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    (∑ m ∈ Finset.range k, (1-1/scaleAt a b^m)*retMass 0 n m) ≤
      4001*(a+b)*(n+3:ℝ)^2 := by
  have h : (∑ m ∈ Finset.range k, (1-1/scaleAt a b^m)*retMass 0 n m) ≤
      (a+b)*∑ m ∈ Finset.range k, (m+1:ℝ)*retMass 0 n m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h1 : 1-1/scaleAt a b^m ≤ (m+1:ℝ)*(a+b) := by
      linarith [missing_factor ha hb m]
    linarith only [mul_le_mul_of_nonneg_right h1 (ret_nn le_rfl n m)]
  linarith only [h,mul_le_mul_of_nonneg_left (age_budget hn ht) (add_nonneg ha hb)]

end
end Theory.KitaevPauli.Ring.TiltedReturns
