import PascalTail

/-!
# Truncating the path mass
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Polynomial Finset

theorem front_succ (n k m : ℕ) (x : ℝ) :
    front n k (m+1) x = front n k m x + (1-x)^k*x^(m+1) * (allCount n k (m+1):ℝ) := by
  unfold front partSum
  rw [sum_range_succ _ (m+1)]
  ring

theorem front_nn (n k m : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ front n k m x :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2.le) k) (part_nonneg _ _ hx.1.le)

theorem front_mu (n k : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) (h : i ≤ j) :
    front n k i x ≤ front n k j x := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [front_succ]
    have hr := sub_pos.mpr hx.2
    have ht := hx.1
    exact ih.trans (le_add_of_nonneg_right (by positivity))

def Decay (r z : ℝ) := ∀ k j : ℕ, cutoff k < j →
    (1-r)^k*r^j ≤ z^k * ((1-2/25)^k*(2/25)^j)

theorem front_tail (n k : ℕ) (hz : 0 ≤ z) (h : Decay r z) (hm : cutoff k ≤ m) :
    front n k m r ≤ front n k (cutoff k) r + z^k * front n k m (2/25) := by
  induction m,hm using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hz k)
      (front_nn _ _ _ (by constructor <;> norm_num)))
  | succ m hm ih =>
    rw [front_succ,front_succ n k m (2/25)]
    linarith only [ih,mul_le_mul_of_nonneg_right (h k (m+1) (by omega))
      (Nat.cast_nonneg (α := ℝ) (allCount n k (m+1)))]

theorem front_full (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    front n k k (1-2*α) = mass α n k * ((n+3:ℕ):ℝ)^k := by
  let s := parameter α
  have hs : 0 ≤ s := (parameter_pos ha).le
  have hα := ha.1
  have he : 1+s = 1/(2*α) := by unfold s parameter;field_simp;ring
  have hr : s/(1+s) = 1-2*α := by rw [he];unfold s parameter;field_simp
  have ev : partSum (allCount n k) k (1-2*α) = value (1-2*α) (free n k) := by
    rw [value,eval_eq_sum_range' (n := k+1) (lt_of_le_of_lt
      (natDegree_map_le.trans (free_degree n k)) (Nat.lt_succ_self _))]
    simp only [partSum,allCount,coeff_map,mul_comm]
    rfl
  change _ = (paths s n k / (((n+3:ℕ):ℝ) * (1+s)^2)^k) * _
  rw [front,ev,← free_value hs,hr,show 1-(1-2*α)=1/(1+s) by rw [he];field_simp;ring,
    mul_pow,← pow_mul,show 2*k = k+k by omega,pow_add,div_pow,one_pow]
  field_simp

end
end Theory.KitaevPauli.Ring.Pascal
