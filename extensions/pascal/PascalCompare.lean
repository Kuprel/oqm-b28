import PascalWindow

/-!
# Comparison of the initial part of two rows with different parameters
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Finset

def Rule (n k m : ℕ) (K : ℝ) : Prop :=
  ∀ i ≤ m, ∀ j ≤ m, i < j →
    (ways k i : ℝ)*allCount n k j ≤ K*((allCount n k i : ℝ)*ways k j)

theorem pair_order (ht : 0 < t) (htr : t < r) (hij : i ≤ j) :
    t^j*r^i ≤ t^i*r^j := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hij
  have he := pow_le_pow_left₀ ht.le htr.le b
  rw [pow_add,pow_add]
  have hr := ht.trans htr
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ t^i*r^i by positivity)]

theorem mix_order (hK : 1 ≤ K) {A B P Q : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : 0 ≤ P) (hpq : P ≤ Q) (hh : A ≤ K*B) :
    Q*A + P*B ≤ K*(Q*B+P*A) := by
  have h₁ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hpq)
  have h₂ := mul_le_mul_of_nonneg_right hK (mul_nonneg hp (add_nonneg ha hb))
  linarith only [h₁,h₂]

def term (n k : ℕ) (t r : ℝ) (i j : ℕ) :=
  (t^i * ways k i) * (r^j * allCount n k j)

theorem ordered (ht : 0 < t) (htr : t < r) (hK : 1 ≤ K)
    (rule : Rule n k m K) (hi : i ≤ m) (hj : j ≤ m) (hij : i ≤ j) :
    term n k t r i j + term n k t r j i ≤
      K*(term n k r t i j + term n k r t j i) := by
  have hr := ht.trans htr
  rcases hij.eq_or_lt with e|e
  · subst j
    unfold term
    have h := mul_le_mul_of_nonneg_right hK
      (show 0 ≤ (r^i * ways k i) * (t^i * allCount n k i) by positivity)
    linarith only [h]
  have hh := mix_order hK (by positivity) (by positivity) (by positivity)
    (pair_order ht htr hij) (rule i hi j hj e)
  unfold term
  linarith only [hh]

theorem paired (ht : 0 < t) (htr : t < r) (hK : 1 ≤ K)
    (rule : Rule n k m K) (hi : i ≤ m) (hj : j ≤ m) :
    term n k t r i j + term n k t r j i ≤
      K*(term n k r t i j + term n k r t j i) := by
  rcases le_total i j with e|e
  · exact ordered ht htr hK rule hi hj e
  · rw [add_comm,add_comm (term n k r t i j)]
    exact ordered ht htr hK rule hj hi e
theorem term_sum (n k m : ℕ) (t r : ℝ) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (m+1), (term n k t r i j + term n k t r j i)) =
      2 * (partSum (ways k) m t * partSum (allCount n k) m r) := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => term n k t r j i),← two_mul]
  simp only [term,partSum,sum_mul,mul_sum]
  exact sum_comm

theorem row_bound (ht : 0 < t) (htr : t < r) (hK : 1 ≤ K) (rule : Rule n k m K) :
    partSum (ways k) m t * partSum (allCount n k) m r ≤
      K*(partSum (ways k) m r * partSum (allCount n k) m t) := by
  have h := sum_le_sum (s := range (m+1)) fun i hi => sum_le_sum (s := range (m+1)) fun j hj =>
    paired ht htr hK rule (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [← Finset.mul_sum,term_sum] at h
  linarith only [h]


def front (n k m : ℕ) (x : ℝ) :=
  (1-x)^k * partSum (allCount n k) m x

theorem front_bound (ht : t ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1)
    (htr : t < r) (hK : 1 ≤ K) (rule : Rule n k m K) :
    front n k m r ≤ K * front n k m t := by
  have h := mul_le_mul_of_nonneg_left (row_bound ht.1 htr hK rule)
    (pow_nonneg (sub_nonneg.mpr hr.2.le) k)
  have hw := mul_le_mul_of_nonneg_left (window_order k m ht hr htr)
    (mul_nonneg (zero_le_one.trans hK) (part_nonneg (allCount n k) m ht.1.le))
  unfold front
  unfold window at hw
  apply le_of_mul_le_mul_left _ (part_pos k m ht.1.le)
  linarith only [h,hw]

end
end Theory.KitaevPauli.Ring.Pascal
