import MarkedOverlapCenter

/-!
# An average criterion and a criterion using the left half alone
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.MarkedOverlap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}
open BondMoment

open Turn

def weighted (u : V n) := ∑ j ∈ range n, ((n:ℝ)-j) * mark n u j

theorem weight_sum (u : V n) : weighted u = ∑ j ∈ range (n+1), front u j := by
  have h := BondMoment.telescope n (front u)
  have e (j : ℕ) : front u (j+1) - front u j = mark n u j := by rw [front_step,add_sub_cancel_left]
  have b : front u 0 = 0 := by simp [front]
  simpa only [weighted,e,b,mul_zero,sub_zero] using h

theorem mean (ht : 0 < t) (hu : Good (D t n) u 0) :
    (((n:ℝ)+1) * t - 1) * (u ⬝ᵥ (direction n *ᵥ u)) = 4 * weighted u := by
  have h : ∑ _j ∈ range (n+1), t * (u ⬝ᵥ (direction n *ᵥ u)) =
      ∑ j ∈ range (n+1), (BondMoment.slope u j + 2 * front u j + 2 * front u (n-j)) :=
    Finset.sum_congr rfl fun j hj => center (Nat.le_of_lt_succ (mem_range.mp hj)) ht hu
  have e : ∑ j ∈ range (n+1), front u (n-j) = ∑ j ∈ range (n+1), front u j := by
    simpa using sum_range_reflect (front u) (n+1)
  have z : ∑ j ∈ range (n+1), BondMoment.slope u j = u ⬝ᵥ (direction n *ᵥ u) := by
    rw [← OneField.total,sum_mulVec,dotProduct_sum]
    rfl
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,e,z,← weight_sum] at h
  push_cast at h
  linarith only [h]

theorem centered_at_failure (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧ ∃ u, Good (D t n) u 0 ∧
      (∀ j ≤ n, BondMoment.slope u j + 2 * front u j + 2 * front u (n-j) ≤ 0) ∧
      (1 ≤ ((n:ℝ)+1) * t → weighted u ≤ 0) := by
  obtain ⟨k,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  have ht := (h.falls j).pos
  refine ⟨_,h.inside j,ht,u,hu,fun i hi => ?_,fun h' => ?_⟩
  · rw [← center hi ht hu]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le hl
  · have he := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') hl
    rw [mean ht hu] at he
    linarith only [he]

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem single_weighted (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 → 1 ≤ ((n:ℝ)+1) * t ∧ 0 < weighted u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,-,bad⟩ := (h.and_eventually (centered_at_failure hp fail)).exists
  exact (ok t hi ht u hu).2.not_ge (bad (ok t hi ht u hu).1)

theorem single_even (h : ∃ᶠ m in atTop, ∀ t ∈ Ioo (firstRoot (2*m)) (lastRoot (2*m)),
    0 < t → ∀ u, Good (D t (2*m)) u 0 → -BondMoment.slope u m < 4 * front u m) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨k,hk⟩ := eventually_atTop.mp (centered_at_failure hp fail)
  obtain ⟨m,ok,hk'⟩ := (h.and_eventually (eventually_ge_atTop k)).exists
  obtain ⟨t,hi,ht,u,hu,no,-⟩ := hk (2*m) (by omega)
  have hz := no m (by omega)
  rw [show 2*m-m = m by omega] at hz
  linarith only [hz,ok t hi ht u hu]

theorem single_odd (h : ∃ᶠ m in atTop, ∀ t ∈ Ioo (firstRoot (2*m+1)) (lastRoot (2*m+1)),
    0 < t → ∀ u, Good (D t (2*m+1)) u 0 →
      -BondMoment.slope u m < 4 * front u m + 2 * mark (2*m+1) u m) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨k,hk⟩ := eventually_atTop.mp (centered_at_failure hp fail)
  obtain ⟨m,ok,hk'⟩ := (h.and_eventually (eventually_ge_atTop k)).exists
  obtain ⟨t,hi,ht,u,hu,no,-⟩ := hk (2*m+1) (by omega)
  have hz := no m (by omega)
  rw [show 2*m+1-m = m+1 by omega,front_step] at hz
  linarith only [hz,ok t hi ht u hu]

end
end Theory.KitaevCut.MarkedOverlap
