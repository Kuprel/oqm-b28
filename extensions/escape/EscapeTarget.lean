import EscapeWeight

/-! Uniform return estimate after an arbitrary number of ordinary moves. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Escape
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def mat (s : ℝ) (n : ℕ) : Table n := (n+3:ℝ)⁻¹ • kernel s n
def rate (n : ℕ) : ℝ := 1 - 1/(20*(n+3:ℝ))
def floorError (n : ℕ) : ℝ := 40*(n+3:ℝ)^2*(9/10:ℝ)^n

theorem rate_nn (n : ℕ) : 0 ≤ rate n := by
  rw [rate,sub_nonneg,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem floor_nn (n : ℕ) : 0 ≤ floorError n := by unfold floorError;positivity

theorem rate_mul (n : ℕ) : (n+3:ℝ)*rate n = (n+3:ℝ)-1/20 := by
  rw [rate]
  field_simp

theorem stochastic (f : Config n → ℝ) (u : Config n) :
    (mat 0 n *ᵥ f) u = (∑ j, f (go u j)) / (n+3:ℝ) := by
  rw [mat,smul_mulVec, Pi.smul_apply,smul_eq_mul,kernel_row,div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [idle,Survival.jump,go]
  split <;> ring

theorem estimate (k : ℕ) (u : Config n) :
    ((mat 0 n)^k *ᵥ singles n) u ≤ rate n ^ k * weight u + (1-rate n ^ k) * floorError n := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero,one_mulVec,pow_zero,one_mul]
    rw [sub_self,zero_mul,add_zero]
    exact dominates u
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,stochastic, div_le_iff₀ (by positivity)]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => ih (go u j))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at h
    push_cast at h
    refine h.trans ?_
    have hr := rate_mul n
    have hb := mul_le_mul_of_nonneg_left (weight_drift u) (pow_nonneg (rate_nn n) k)
    rw [pow_succ]
    have hw := congrArg (fun t => t*(rate n^k*(weight u-floorError n))) hr
    have he : 20 * (2 * (n+3:ℝ)^2 * (9/10:ℝ)^n) = floorError n := by rw [floorError];ring
    linarith only [hb,hw,congrArg (fun t => rate n^k*t) he]

theorem unmarked (k : ℕ) (u : Config n) :
    ((mat 0 n)^k *ᵥ singles n) u ≤ 10 * rate n ^ k + floorError n := by
  have hr := pow_nonneg (rate_nn n) k
  linarith only [estimate k u,mul_le_mul_of_nonneg_left (weight_le u) hr,
    mul_nonneg hr (floor_nn n)]

end
end Theory.KitaevPauli.Ring.Escape
