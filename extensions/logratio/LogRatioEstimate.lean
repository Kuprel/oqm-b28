import LogRatioRates

/-!
# A LogRatio estimate independent of the number of sites
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LogRatio
open Matrix Finset Set
open scoped Topology
noncomputable section

variable {m n i j k : ℕ} {a b r s t c p q K h z : ℝ}

variable {X : Type}
open Real

theorem collect (n i : ℕ) (z : ℝ) : (∑ j ∈ range n, if j = i then z else 0) =
    if i < n then z else 0 := by simp

namespace System
variable (S : System z n X) (u : X → ℝ)

def Balanced : Prop :=
  ∀ x, (∑ j ∈ range n, S.w j x * u (S.E j x)) = S.V x * u x

theorem near (hi : i < n) (hj : j < n) (x : X) :
    log (S.w j x / S.w j (S.E i x)) ≤
      (if j = i+1 then (3*z) else 0) + (if j = i+2 then (3*z) else 0) := by
  by_cases h : j = i+1
  · rw [ite_eq_left h,ite_eq_right (show j ≠ i+2 by omega),add_zero]
    exact S.cost_ratio j _ _
  rw [ite_eq_right h, zero_add]
  by_cases k : j = i+2
  · rw [ite_eq_left k]; exact S.cost_ratio j _ _
  rw [ite_eq_right k,S.same i j hi hj h k,div_self (S.wpos j x).ne',log_one]

variable (hu : ∀ x, 0 < u x)
include hu

theorem grad_term (hi : i < n) (hj : j < n) (x : X) :
    S.Q u j x * (S.grad u i (S.E j x) - S.grad u i x) ≤
      S.Q u j (S.E i x) - S.Q u j x +
      (if j = i then speed z * (S.grad u i x + 15*z) - 21*z * S.Q u i x - 8 else 0) +
      (if j = i+1 then 3*z * S.Q u (i+1) x else 0) +
      (if j = i+2 then 3*z * S.Q u (i+2) x else 0) := by
  by_cases ij : j = i
  · subst j
    simp only [ite_true,ite_eq_right (show i ≠ i+1 by omega),
      ite_eq_right (show i ≠ i+2 by omega),add_zero]
    linarith only [S.grad_self u hu hi x]
  rw [S.grad_step u hu hi hj,ite_eq_right ij,add_zero]
  have a := other_step (S.jump u hu hj x) (S.jump u hu hj (S.E i x)) (S.near hi hj x)
  refine a.trans (le_of_eq ?_)
  split_ifs <;> subst_vars <;> first | omega | ring

theorem totals (bal : S.Balanced u) (x : X) :
    ∑ j ∈ range n, S.Q u j x = S.V x := by
  calc
    _ = (∑ j ∈ range n, S.w j x * u (S.E j x)) / u x := by
      rw [sum_div]
      exact sum_congr rfl fun j hj => by rw [Q,ite_eq_left (mem_range.mp hj),mul_div_assoc]
    _ = _ := by rw [bal, mul_div_cancel_right₀ _ (hu x).ne']

theorem estimate (bal : S.Balanced u) (i : ℕ) (hi : i < n) (x : X) :
    drift n S.E (S.Q u) (S.grad u i) x ≤
      speed z * (S.grad u i x + 15*z) - 21*z * S.Q u i x +
      3*z * S.Q u (i+1) x + 3*z * S.Q u (i+2) x := by
  have h := sum_le_sum (s := range n) fun j hj => S.grad_term u hu hi (mem_range.mp hj) x
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,
    S.totals u hu bal,S.totals u hu bal,collect,collect,collect,ite_eq_left hi] at h
  unfold drift
  have hp : 0 ≤ 3*z := by linarith [S.hz]
  split_ifs at h <;> linarith only [h, S.cost i hi x, mul_nonneg hp (S.nn u hu (i+1) x),
    mul_nonneg hp (S.nn u hu (i+2) x)]

theorem harnack [Fintype X] (bal : S.Balanced u) (hi : i < n) (x : X) :
    u (S.E i x) ≤ exp (35*z) * u x := by
  have h := log_control S.hz (S.nn u hu) (S.outside u) (S.grad u) (fun _ hj => S.reverse u hj)
    (S.estimate u hu bal) hi x
  exact (div_le_iff₀ (hu x)).mp ((log_le_iff_le_exp (div_pos (hu _) (hu _))).mp h)

end System

end
end Theory.KitaevCut.LogRatio
