import InsetRealization

/-!
# From entrywise errors to quadratic inequalities

The errors may have either sign. A separate row and column bound
allows the proposed matrix to be nonsymmetric.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Defect
open Matrix Finset
noncomputable section

variable {I : Type} [Fintype I]
variable {a b σ δ : ℝ}

def value (D : Matrix I I ℝ) (x y : I → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * D i j * y j

theorem one_entry (x y : ℝ) (h : |a| ≤ b) :
    2 * (x * a * y) ≤ x^2 * b + b * y^2 := by
  have hb := (abs_nonneg a).trans h
  have hp : 2 * (x * a * y) ≤ 2 * (|x| * b * |y|) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul]
    gcongr
  have hs := mul_nonneg hb (sq_nonneg (|x| - |y|))
  nlinarith [sq_abs x, sq_abs y, congrArg (fun t => b*t) (sq_abs x),
    congrArg (fun t => b*t) (sq_abs y)]

theorem estimate {D E : Matrix I I ℝ}
    (entry : ∀ i j, |D i j| ≤ E i j)
    (row : ∀ i, ∑ j, E i j ≤ σ) (col : ∀ j, ∑ i, E i j ≤ σ)
    (x : I → ℝ) :
    value D x x ≤ σ * ∑ i, (x i)^2 := by
  have h : 2 * value D x x ≤ ∑ i, ∑ j, ((x i)^2 * E i j + E i j * (x j)^2) := by
    unfold value
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      one_entry _ _ (entry i j)
  simp only [Finset.sum_add_distrib] at h
  have hr : (∑ i, ∑ j, (x i)^2 * E i j) ≤ σ * ∑ i, (x i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum, mul_comm σ]
    exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  have hc : (∑ i, ∑ j, E i j * (x j)^2) ≤ σ * ∑ i, (x i)^2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)
  linarith

theorem uniform {D : Matrix I I ℝ} (entry : ∀ i j, |D i j| ≤ δ)
    (room : (Fintype.card I : ℝ) * δ ≤ σ) (x : I → ℝ) :
    value D x x ≤ σ * ∑ i, (x i)^2 := by
  refine estimate (E := Matrix.of fun _ _ => δ) entry ?_ ?_ x
  · intro i
    simpa using room
  · intro j
    simpa using room

variable [DecidableEq I]

theorem shifted {D : Matrix I I ℝ} (entry : ∀ i j, |D i j + (if i = j then σ else 0)| ≤ δ)
    (room : (Fintype.card I : ℝ) * δ ≤ σ) (x : I → ℝ) :
    value D x x ≤ 0 := by
  let H : Matrix I I ℝ := Matrix.of fun i j => D i j + if i = j then σ else 0
  have h : value H x x ≤ σ * ∑ i, (x i)^2 := uniform entry room x
  have he : value H x x = value D x x + σ * ∑ i, (x i)^2 := by
    simp only [value, H, Matrix.of_apply, _root_.mul_add, _root_.add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_ite, ite_mul]
    ring
  linarith

end
end Theory.KitaevCut.Inset.Machine.Defect
