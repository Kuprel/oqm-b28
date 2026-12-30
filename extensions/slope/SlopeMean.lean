import SlopeRows

/-!
# Mean occupation under the positive amplitudes

Act on the constant vector, then pair against the ground vector. This
gives a finite identity and a characterization of zero energy density
in terms of the limiting mean. No normalization is imposed on the state.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Slope
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Green Filter
open scoped Fin.CommRing ComplexOrder MatrixOrder Topology
noncomputable section

variable {n : ℕ} {t : ℝ} {u : Vec n}

/-- An occupied bit in the spin convention has value zero in Lean. -/
def occupied (x : Index n) : ℝ := ∑ j : Fin (n+3), if x j = 0 then (1:ℝ) else 0

def mean (u : Vec n) : ℝ := (u ⬝ᵥ occupied) / (count n * (u ⬝ᵥ (1 : Vec n)))

theorem row_one (t : ℝ) (x : Index n) :
    row t (1 : Vec n) x = (4*t) * occupied x - (2*t)*count n := by
  have e (j : Fin (n+3)) : term t (1 : Vec n) x j =
      (4*t)*(if x j = 0 then (1:ℝ) else 0) - 2*t := by
    simp only [term, Pi.one_apply]
    split <;> ring
  simp only [row, e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
    occupied, count]
  ring

theorem mass_pos (hu : State (parameter t) u) : 0 < u ⬝ᵥ (1 : Vec n) := by
  apply Finset.sum_pos'
  · exact fun x _ => mul_nonneg (hu.positive x) (by simp)
  exact ⟨ref n,Finset.mem_univ _,mul_pos hu.atRef (by simp)⟩

theorem mean_identity (ht : 0 < t) (hu : State (parameter t) u) :
    value n t / count n = t^2 + t*(4 * mean u - 2) := by
  have e : row t (1 : Vec n) =
      (4*t) • (occupied (n := n)) - ((2*t)*count n) • (1 : Vec n) := by
    funext x
    rw [row_one, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Pi.one_apply, mul_one]
  have h := dot_eq ht hu (1 : Vec n)
  rw [e, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, cost] at h
  have hn : 0 < count n := by unfold count; positivity
  have hm := mass_pos hu
  unfold mean
  field_simp
  linear_combination -h

theorem mean_weight (ht : 0 < t) (hu : State (parameter t) u) :
    mean u = 1/2 - t/4 + t * Single.weight (parameter t) n / (4 * count n) := by
  have en := Single.energy (parameter_mem ht) n
  have hn : 0 < count n := by unfold count; positivity
  have hp := (parameter_mem ht).1
  have ha : 1 - 2 * parameter t = t * parameter t := by
    unfold parameter; field_simp; ring
  rw [ha] at en
  have hv : value n t = t^2 * Single.weight (parameter t) n := by
    unfold value scaled
    field_simp
    linear_combination en
  have h := mean_identity ht hu
  rw [hv, div_eq_iff hn.ne'] at h
  field_simp
  apply mul_left_cancel₀ ht.ne'
  linear_combination -2*h

theorem mean_limit (ht : 0 < t) {w : (n : ℕ) → Vec n}
    (hw : ∀ n, State (parameter t) (w n)) :
    Tendsto (fun n => mean (w n)) atTop
      (𝓝 (1/2 - t/4 + (2 / (parameter t)^2) * densityE (parameter t) / (4*t))) := by
  have h := ring_limit (Ioo_subset_Icc_self (parameter_mem ht))
  have h' : Tendsto (fun n => ringE (parameter t) n / count n) atTop
      (𝓝 (densityE (parameter t))) := by
    simpa only [count, Nat.cast_add, Nat.cast_ofNat] using h
  have he (n : ℕ) : mean (w n) =
      1/2 - t/4 + (2 / (parameter t)^2) * (ringE (parameter t) n / count n) / (4*t) := by
    have h₁ := mean_identity ht (hw n)
    unfold value scaled at h₁
    rw [← mul_div_assoc,h₁]
    field_simp
    ring
  simp_rw [he]
  exact tendsto_const_nhds.add ((tendsto_const_nhds.mul h').div_const _)

theorem mean_iff (ht : 0 < t) {w : (n : ℕ) → Vec n}
    (hw : ∀ n, State (parameter t) (w n)) :
    Tendsto (fun n => mean (w n)) atTop (𝓝 (1/2 - t/4)) ↔ densityE (parameter t) = 0 := by
  have h := mean_limit ht hw
  constructor
  · intro h'
    have e := tendsto_nhds_unique h h'
    have hp := (parameter_mem ht).1
    field_simp at e
    linarith
  · intro e
    simpa only [e, mul_zero, zero_div, add_zero] using h

end
end Theory.KitaevPauli.Ring.Slope
