import GreenLimitMetric

/-!
# Size of a response to the trial vector at either coupling
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenLimit
open KitaevCut UnsolvedTargets ConeLimit Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {u v w : Green.Vec n} {P G H : Green.Mat n}

open ConeWeights

theorem ring_lower (ha : a = 9/20 ∨ a = 5/11) (hn : 10^130 ≤ n+3) :
    ((n+3:ℕ):ℝ) ≤ 10^56 * (2 * ringE a n) := by
  have ht := KitaevSpin.six (α := a)
    (by rcases ha with rfl|rfl <;> constructor <;> norm_num)
  have hw := (abs_le.mp (KitaevLimit.ring_error (α := a)
    (by rcases ha with rfl|rfl <;> constructor <;> norm_num) n)).1
  have h : (10:ℝ)^130 ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn
  linarith only [h,hw,mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α := ℝ) (n+3))]

theorem response_pair (ha : a = 9/20 ∨ a = 5/11) (hn : 10^130 ≤ n+3)
    (hw : Green.op a n *ᵥ w = ((n+3:ℕ):ℝ) • product n) :
    w ⬝ᵥ w ≤ 10^56 * (w ⬝ᵥ product n) := by
  have h := energy_metric (show a ≠ 0 by rcases ha with rfl|rfl <;> norm_num) w
  rw [hw,dotProduct_smul,smul_eq_mul] at h
  have e := mul_le_mul_of_nonneg_right (ring_lower ha hn) (metric_nonneg w)
  have hN : 0 < ((n+3:ℕ):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hN
  have p := mul_nonneg hN.le (metric_nonneg w)
  rcases ha with rfl|rfl <;> linarith only [e,h,p]

theorem response_sq (ha : a = 9/20 ∨ a = 5/11) (hn : 10^130 ≤ n+3)
    (hw : Green.op a n *ᵥ w = ((n+3:ℕ):ℝ) • product n) :
    w ⬝ᵥ w ≤ 10^112 * (product n ⬝ᵥ product n) := by
  have h := metric_nonneg (w - (10^56:ℝ) • product n)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (product n) w] at h
  linarith only [response_pair ha hn hw,h]

theorem response_size (ha : a = 9/20 ∨ a = 5/11) (hn : 10^130 ≤ n+3)
    (hw : Green.op a n *ᵥ w = ((n+3:ℕ):ℝ) • product n) :
    10^10 * nsq ((100:ℂ) • signedLift w) ≤ ((n+3:ℕ):ℝ) * nsq (trial (n+3)) := by
  have h : (10:ℝ)^130 ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn
  have h' := mul_le_mul_of_nonneg_right h (product_pos n).le
  rw [nsq_smul,metric_sq,product_sq]
  norm_num at h' ⊢
  linarith only [h',response_sq ha hn hw,product_pos n]

end
end Theory.KitaevPauli.Ring.GreenLimit
