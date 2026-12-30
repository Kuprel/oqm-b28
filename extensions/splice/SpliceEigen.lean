import SpliceArm

/-!
# A positive eigenvector without a connectivity hypothesis

This applies at the decoupled endpoint of the interpolation, where the
square has two identical ground energies.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Splice
open Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ} {w : ι → ℝ}

omit [DecidableEq ι] in
theorem lower_of_eigen (hs : Mᵀ = M) (hn : Neg M) (hw : ∀ i, 0 < w i)
    (h : M *ᵥ w = r • w) (v : ι → ℝ) : r * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  let f (i j : ι) := v i ^ 2 / w i * (M i j * w j)
  have eq : ∑ i, ∑ j, f i j = r * (v ⬝ᵥ v) := by
    rw [dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [← Finset.mul_sum]
    change _ * (M *ᵥ w) i = _
    rw [h,Pi.smul_apply,smul_eq_mul]
    have hp := hw i
    field_simp
  have hh : ∀ i j, f i j + f j i ≤ 2 * (v i * (M i j * v j)) := by
    intro i j
    have hi := hw i
    have hj := hw j
    have hm : M j i = M i j := congrFun (congrFun hs i) j
    unfold f
    rw [hm]
    by_cases hne : i = j
    · subst j
      apply le_of_eq
      field_simp
      ring
    field_simp
    linarith [mul_nonpos_of_nonpos_of_nonneg (hn i j hne)
      (sq_nonneg (v i*w j - v j*w i))]
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh i j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h1
  rw [show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from Finset.sum_comm,eq] at h1
  change r * (v ⬝ᵥ v) + r * (v ⬝ᵥ v) ≤ 2 * (v ⬝ᵥ (M *ᵥ v)) at h1
  linarith

omit [DecidableEq ι] in
theorem bottom_of_eigen (hs : Aᵀ = A) (hn : Neg (A*A)) (hw : ∀ i, 0 < w i)
    (h : A *ᵥ w = r • w) (v : ι → ℝ) : r^2 * (v ⬝ᵥ v) ≤ q A v := by
  classical
  rw [q_eq hs]
  refine lower_of_eigen (by rw [transpose_mul,hs]) hn hw ?_ v
  rw [← mulVec_mulVec,h,mulVec_smul,h,smul_smul,pow_two]

omit [DecidableEq ι] in
theorem positive_good [Nonempty ι] (hs : Aᵀ = A) (hn : Neg (A*A)) (hw : ∀ i, 0 < w i)
    (h : A *ᵥ w = r • w) : ∃ u, Good A u r ∧ ∀ i, 0 < u i := by
  have a : 0 < w ⬝ᵥ w := Finset.sum_pos
    (fun i _ => mul_pos (hw i) (hw i)) Finset.univ_nonempty
  let k := (√(w ⬝ᵥ w))⁻¹
  have b : 0 < k := by unfold k; positivity
  have c : ∀ i, 0 < (k • w) i := fun i => mul_pos b (hw i)
  refine ⟨k • w,⟨fun i => (c i).le,?_,?_,bottom_of_eigen hs hn hw h⟩,c⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two]
    unfold k
    rw [inv_pow,Real.sq_sqrt a.le,inv_mul_cancel₀ a.ne']
  · rw [mulVec_smul,h,smul_comm]

end
end Theory.KitaevCut.Splice
