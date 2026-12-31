import SurvivalThreshold

/-!
# A single change of sign suffices

Only compare each integer count with a fixed binomial threshold.
Arbitrary fluctuations inside either of the two groups are allowed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevPauli.Ring.Survival
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k : ℕ} {a b r s t c d p K x y α β : ℝ}

open Polynomial

def above (n j : ℕ) := 8^(n+3)*count n ((n+3)^2) j
def reference (n j : ℕ) := (n+3)^((n+3)^2) * (2*(n+3)^2).choose j

def Crossing (n r : ℕ) : Prop := r ≤ (n+3)^2 ∧
  (∀ j < r, reference n j ≤ above n j) ∧
  (∀ j, r < j → j ≤ (n+3)^2 → above n j ≤ reference n j)

def Crossings : Prop := ∀ m : ℕ, ∃ n ≥ m, ∃ r, Crossing n r

theorem threshold_coeff (n j : ℕ) :
    (threshold n).coeff j = (above n j : ℝ) - (reference n j : ℝ) := by
  rw [threshold,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_one_add_X_pow,
    realPoly,coeff_map,above,reference,count]
  push_cast
  rfl

theorem Crossing.left {r : ℕ} (h : Crossing n r) (hj : j < r) :
    0 ≤ (threshold n).coeff j := by
  rw [threshold_coeff,sub_nonneg]
  exact_mod_cast h.2.1 j hj

theorem Crossing.right {r : ℕ} (h : Crossing n r) (hj : r < j) :
    (threshold n).coeff j ≤ 0 := by
  rw [threshold_coeff,sub_nonpos]
  suffices above n j ≤ reference n j by exact_mod_cast this
  rcases le_or_gt j ((n+3)^2) with hk|hk
  · exact h.2.2 j hj hk
  rw [above,count_zero n hk,mul_zero]
  exact Nat.zero_le _

theorem powers (hs : 0 ≤ s) (hst : s ≤ t) (hij : i ≤ j) :
    t^i * s^j ≤ s^i * t^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add,pow_add]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst k)
    (mul_nonneg (pow_nonneg hs i) (pow_nonneg (hs.trans hst) i))
  linarith only [h]

theorem Crossing.transfer {r : ℕ} (h : Crossing n r) (hs : 0 < s) (hst : s < t)
    (ht : 0 ≤ eval t (threshold n)) : 0 ≤ eval s (threshold n) := by
  have hcomp : eval t (threshold n) * s^r ≤ eval s (threshold n) * t^r := by
    rw [eval_eq_sum,eval_eq_sum,Polynomial.sum,Polynomial.sum,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc,mul_assoc]
    rcases lt_trichotomy j r with hj|hj|hj
    · exact mul_le_mul_of_nonneg_left (powers hs.le hst.le hj.le) (h.left hj)
    · subst j
      rw [mul_comm (t^r)]
    exact mul_le_mul_of_nonpos_left
      (by simpa only [mul_comm] using powers hs.le hst.le hj.le) (h.right hj)
  exact nonneg_of_mul_nonneg_left ((mul_nonneg ht (pow_nonneg hs.le r)).trans hcomp)
    (pow_pos (hs.trans hst) r)

theorem single_of_crossings (h : Crossings)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_pass _ hp hpos
  intro m
  obtain ⟨n,hn,_,ht⟩ := h m
  exact ⟨n,hn,fun _ _ hs hlt he => ht.transfer hs hlt he⟩

end
end Theory.KitaevPauli.Ring.Survival
