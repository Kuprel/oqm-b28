import ReturnInterval

/-!
# Coefficientwise positivity from the affine matrix pencil
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


open InverseMoment Polynomial

def Positive (f : Polynomial ℤ) : Prop := ∀ i, 0 ≤ f.coeff i

theorem Positive.add {f g : Polynomial ℤ} (hf : Positive f) (hg : Positive g) :
    Positive (f+g) := fun i => by
  rw [coeff_add]
  exact add_nonneg (hf i) (hg i)

theorem Positive.mul {f g : Polynomial ℤ} (hf : Positive f) (hg : Positive g) :
    Positive (f*g) := fun i => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hf _) (hg _)

theorem positive_one : Positive 1 := by
  intro i
  simp [coeff_one]
  split <;> simp

theorem positive_X : Positive X := by
  intro i
  rw [coeff_X]
  split <;> simp

theorem positive_dot {ι : Type} [Fintype ι] {v w : ι → Polynomial ℤ}
    (hv : ∀ i, Positive (v i)) (hw : ∀ i, Positive (w i)) : Positive (v ⬝ᵥ w) := by
  intro i
  classical
  rw [dotProduct]
  generalize (Finset.univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,coeff_add]
    exact add_nonneg (((hv a).mul (hw a)) i) ih

theorem affine_value {f : Polynomial ℤ} (h : f.natDegree ≤ 1) (t : ℝ) :
    evaluate t f = (f.coeff 0 : ℝ) + t * (f.coeff 1 : ℝ) := by
  have hp := f.as_sum_range_C_mul_X_pow' (show f.natDegree < 2 by omega)
  apply_fun evaluate t at hp
  rw [hp]
  simp [Finset.sum_range_succ,eval_X,mul_comm]

theorem positive_affine {f : Polynomial ℤ} (h : f.natDegree ≤ 1)
    (hp : ∀ t : ℝ, 0 < t → 0 ≤ evaluate t f) : Positive f := by
  have hm : ∀ t : ℝ, 0 < t → 0 ≤ (f.coeff 0 : ℝ) + t * (f.coeff 1 : ℝ) := by
    intro t ht
    rw [← affine_value h]
    exact hp t ht
  have hz : (0:ℝ) ≤ f.coeff 0 := by
    have hc : IsClosed {t : ℝ | 0 ≤ (f.coeff 0 : ℝ) + t * (f.coeff 1 : ℝ)} :=
      isClosed_le continuous_const (by fun_prop)
    have hs := closure_minimal (show Ioi (0:ℝ) ⊆ _ from fun t ht => hm t ht) hc
    rw [closure_Ioi] at hs
    simpa using (show (0:ℝ) ≤ (f.coeff 0 : ℝ) + 0 * (f.coeff 1 : ℝ) from hs (le_refl (0:ℝ)))
  have ho : (0:ℤ) ≤ f.coeff 1 := by
    by_contra! hh
    have he : (f.coeff 1 : ℝ) ≤ -1 := by exact_mod_cast (show f.coeff 1 ≤ -1 by omega)
    have ha : 0 < (f.coeff 0:ℝ)+1 := by positivity
    linarith only [hm _ ha,mul_le_mul_of_nonneg_left he ha.le]
  rintro (_|_|i)
  · exact_mod_cast hz
  · exact ho
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

theorem kernel_nonneg (ht : 0 < t) (i j : Cube n) : 0 ≤ kernel t n i j := by
  by_cases h : i = j
  · subst j
    have hh := semidefinite ht (Pi.single i (1:ℝ))
    rw [single_one_dotProduct,mulVec_single_one] at hh
    exact hh
  · obtain ⟨_,hs⟩ := has_site ht n
    simp only [kernel,step,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply_ne h,smul_zero,zero_sub,add_zero]
    exact neg_nonneg.mpr (hs.neg i j h)

theorem matrix_positive (i j : Cube n) : Positive (pencilMatrix n i j) := by
  apply positive_affine (order_matrix n i j)
  intro t ht
  change 0 ≤ (evaluate t).mapMatrix (pencilMatrix n) i j
  rw [eval_matrix]
  exact kernel_nonneg ht i j

end
end Theory.KitaevCut.Return
