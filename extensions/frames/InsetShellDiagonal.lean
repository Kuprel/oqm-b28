import InsetShellCore
import InsetMinorProof
import InsetGuardRepresent

/-!
# Diagonal storage on the smaller bases

The weight in the row sum can differ at each index. Rescaling a
test vector coordinatewise reduces the proof to 2|uv| ≤ u²+v².
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Inset.Machine.Shell
open Matrix Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem weighted_form (M : Matrix I I ℝ) (hM : Mᵀ = M)
    (x a : I → ℝ) (ha : ∀ i, 0 < a i) :
    x ⬝ᵥ M *ᵥ x ≤ ∑ i, (x i / a i)^2 * a i * ∑ j, |M i j| * a j := by
  let f (i j : I) := (x i / a i)^2 * a i * (|M i j| * a j)
  have local_bound (i j : I) : 2 * (x i * (M i j * x j)) ≤ f i j + f j i := by
    have hj : M j i = M i j := congrFun (congrFun hM i) j
    have p := (ha i).le
    have q := (ha j).le
    have z := mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg (M i j)) p) q)
        (sq_nonneg (|x i / a i| - |x j / a j|))
    have b : |x i / a i| * a i = |x i| := by rw [abs_div,abs_of_pos (ha i),div_mul_cancel₀ _ (ha i).ne']
    have c : |x j / a j| * a j = |x j| := by rw [abs_div,abs_of_pos (ha j),div_mul_cancel₀ _ (ha j).ne']
    have e := le_abs_self (x i * (M i j * x j))
    rw [abs_mul,abs_mul,← b,← c] at e
    unfold f
    rw [hj,← sq_abs (x i / a i),← sq_abs (x j / a j)]
    linarith only [z,e]
  have s := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => local_bound i j))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at s
  have r : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [r] at s
  change ∑ i, x i * (∑ j, M i j * x j) ≤ _
  simp only [f,← Finset.mul_sum] at s
  linarith only [s]

theorem dominance (M : Matrix I I ℝ) (hM : Mᵀ = M) (d a : I → ℝ) (ha : ∀ i, 0 < a i)
    (bound : ∀ i, (∑ j, |M i j| * a j) ≤ d i * a i) :
    (diagonal d - M).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun x => ?_⟩
  · simp only [IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_sub,
      diagonal_transpose,hM]
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg]
  refine (weighted_form M hM x a ha).trans ?_
  rw [dotProduct]
  apply sum_le_sum
  intro i _
  rw [Matrix.mulVec_diagonal]
  apply (mul_le_mul_of_nonneg_left (bound i) (mul_nonneg (sq_nonneg (x i/a i)) (ha i).le)).trans
  exact le_of_eq (by field_simp [(ha i).ne'])

end
end Theory.KitaevCut.Inset.Machine.Shell
