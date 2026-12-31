import FractionOrder

/-!
# A bound on how far endpoint fractions can decrease
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

/-- If d is positive, a decrease by a factor of up to m/d is allowed. -/
def Drops (n l m d : ℕ) : Prop :=
  d ≤ m ∧ ∀ i j : ℕ, i < j → j ≤ l →
    d * (ret n l i * count n l j) ≤ m * (ret n l j * count n l i)

theorem pair {a b u v r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hrs : r ≤ s) (h : r*b ≤ s*a) :
    r*(b*u+a*v) ≤ s*(a*u+b*v) := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hvu),
    mul_nonneg (sub_nonneg.mpr hrs) (mul_nonneg (add_nonneg ha hb) hv)]

variable {q : ℕ}

theorem Drops.real (h : Drops n l m q) (hij : i ≤ j) (hj : j ≤ l) :
    (q:ℝ)*(oneC n l i*allC n l j) ≤ (m:ℝ)*(allC n l i*oneC n l j) := by
  unfold oneC allC
  rw [mul_comm (count n l i:ℝ)]
  rcases hij.eq_or_lt with rfl|ht
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.1) (by positivity)
  exact_mod_cast h.2 i j ht hj

theorem Drops.compare (h : Drops n l m q) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (q:ℝ) * (back x n l / paths x n l) ≤ (m:ℝ) * (back y n l / paths y n l) := by
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (paths_pos hx n l) (paths_pos (hx.trans hxy) n l)]
  let f := allC n l
  let g := oneC n l
  let I := Finset.range (l+1)
  let H (i j : ℕ) := (q:ℝ)*((g i*x^i)*(f j*y^j)) - (m:ℝ)*((f i*x^i)*(g j*y^j))
  have step (i j : ℕ) (hij : i ≤ j) (hj : j ≤ l) : H i j + H j i ≤ 0 := by
    have hy := hx.trans hxy
    have hfg : 0 ≤ f i*g j := by unfold f g allC oneC; positivity
    have hgf : 0 ≤ g i*f j := by unfold f g allC oneC; positivity
    have ht := pair hfg hgf (by positivity) (mixed_powers hx hxy hij)
      (Nat.cast_le.mpr h.1) (h.real hij hj)
    unfold H
    change (q:ℝ) * _ ≤ _ at ht
    linarith only [ht]
  have hs : ∑ i ∈ I, ∑ j ∈ I, (H i j + H j i) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => ?_
    rcases le_total i j with hu|hu
    · exact step i j hu (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [add_comm]
    exact step j i hu (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun i j => H j i)] at hs
  simp only [H,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul] at hs
  unfold I f g at hs
  rw [back_formula,back_formula,total_formula,total_formula]
  linarith only [hs]

end
end Theory.KitaevPauli.Ring.Fraction
