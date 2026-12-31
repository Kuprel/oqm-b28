import StepGainCompare

/-!
# Uniform bounds with a moving root of a finite determinant
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.StepGain
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Splice Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem root_total (ht : 0 < t) (hr : (D t n).det = 0) : total t n ≤ 1 := by
  obtain ⟨u,hu⟩ := root_witness ht hr
  obtain ⟨v,s,hv⟩ := exists_arm ht n
  rw [total_eq ht hv]
  have h := hv.least u
  rw [hu.unit,mul_one,q,arm,add_mulVec,kernel hu,zero_add,
    unit_image (L_symm _) (L_sq _),hu.unit] at h
  exact h

theorem partial_compare (hc : FloorAt a c) (hb : 0 < b) (N : ℕ) :
    (∑ i ∈ range N, compareAt a b i) ≤ (2 * signal b N ^ 2) / c := by
  refine le_trans (sum_le_sum (s := range N) (fun i _ => upper_compare hc hb i)) ?_
  rw [← sum_div,sum_add_distrib,sum_gain,sum_inc,start hb]
  apply div_le_div_of_nonneg_right _ hc.1.le
  nlinarith only [signal_ge hb N]

theorem budget (ha : 0 < a) (hc : FloorAt a c) (hab : a ≤ b)
    (hr : (D b N).det = 0) :
    (∑ i ∈ range N, compareAt a b i) ≤ 2/(a^2*c) := by
  have hb := ha.trans_le hab
  apply (partial_compare hc hb N).trans
  have h := root_total hb hr
  rw [total,mul_pow] at h
  have e := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab 2)
    (sq_nonneg (signal b N))).trans h
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ hc.1.le
  apply (le_div_iff₀ (by positivity : 0 < a^2)).mpr
  linarith only [e]

theorem root_budget (ha : 0 < a) (h : (D a n).det = 0) :
    ∃ C > 0, ∀ N b, a ≤ b → (D b N).det = 0 →
      (∑ i ∈ range N, compareAt a b i) ≤ C := by
  obtain ⟨c,hc⟩ := floor_exists ha (bulk_pos_of_root ha h)
  have hp := hc.1
  exact ⟨2/(a^2*c),by positivity,fun _ _ hab hr => budget ha hc hab hr⟩

end
end Theory.KitaevCut.StepGain
