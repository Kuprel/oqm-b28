import EndpointSupport

/-!
# Conditioning on the number of marks

Sample uniformly among paths with a given number of marks. An increasing
probability of one occupied site at each end gives the same comparison
for the path ensemble with any two positive mark weights.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Endpoint
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def Ordered (n k : ℕ) : Prop :=
  ∀ j < k, ret n k j * count n k (j+1) ≤ ret n k (j+1) * count n k j

theorem Ordered.real (h : Ordered n k) (hj : j < k) :
    oneC n k j*allC n k (j+1) ≤ oneC n k (j+1)*allC n k j := by
  unfold oneC allC
  exact_mod_cast h j hj

theorem Ordered.cross (h : Ordered n k) (hij : i ≤ j) (hj : j ≤ k) :
    oneC n k i*allC n k j ≤ oneC n k j*allC n k i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    apply le_of_mul_le_mul_right _ (all_pos n (by omega : j ≤ k))
    have a := mul_le_mul_of_nonneg_right (ih (by omega)) (all_pos n hj).le
    have b := mul_le_mul_of_nonneg_right (h.real (by omega : j < k))
      (all_pos n (by omega : i ≤ k)).le
    linarith only [a,b]

theorem mixed_powers (hx : 0 ≤ x) (hxy : x ≤ y) (hij : i ≤ j) :
    x^j*y^i ≤ x^i*y^j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add,pow_add]
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy d)
    (mul_nonneg (pow_nonneg hx i) (pow_nonneg (hx.trans hxy) i))
  linarith only [e]

theorem Ordered.compare (h : Ordered n k) (hx : 0 ≤ x) (hxy : x ≤ y) :
    back x n k / paths x n k ≤ back y n k / paths y n k := by
  rw [div_le_div_iff₀ (paths_pos hx n k) (paths_pos (hx.trans hxy) n k)]
  let f := allC n k
  let g := oneC n k
  let I := Finset.range (k+1)
  have he : 0 ≤ ∑ i ∈ I, ∑ j ∈ I,
      (f i*g j - f j*g i)*(x^i*y^j - x^j*y^i) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have di := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have dj := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rcases le_total i j with h'|h'
    · apply mul_nonneg _ (sub_nonneg.mpr (mixed_powers hx hxy h'))
      simp only [f,g]
      linarith only [h.cross h' dj]
    apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (mixed_powers hx hxy h'))
    simp only [f,g]
    linarith only [h.cross h' di]
  have split (i j : ℕ) :
      (f i*g j - f j*g i)*(x^i*y^j - x^j*y^i) =
        (f i*x^i)*(g j*y^j) - (g i*x^i)*(f j*y^j) +
        (g i*y^i)*(f j*x^j) - (f i*y^i)*(g j*x^j) := by ring
  simp only [split,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul] at he
  unfold I f g at he
  rw [back_formula,back_formula,total_formula,total_formula]
  linarith only [he]

end
end Theory.KitaevPauli.Ring.Endpoint
