import ConeWeightsRows

/-!
# Retaining a sum of squares in the coefficient test
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeSquare
open InverseCone ConeWeights KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {r v : ι → ℝ}
variable {n m k : ℕ} {b t α β p : ℝ}

def gram (V : Fin k → ι → ℝ) (i j : ι) : ℝ := ∑ l, V l i * V l j

omit [Fintype ι] in
theorem gram_swap (V : Fin k → ι → ℝ) (i j : ι) : gram V i j = gram V j i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem gram_sum (V : Fin k → ι → ℝ) (v : ι → ℝ) :
    (∑ i, ∑ j, gram V i j * v i * v j) = ∑ l, (V l ⬝ᵥ v)^2 := by
  simp only [gram,Finset.sum_mul,dotProduct,pow_two]
  conv_rhs =>
    enter [2,l]
    enter [2,i]
    rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun l i => ∑ j, V l i * v i * (V l j * v j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def residual (b : ℝ) (r : ι → ℝ) (A : Matrix ι ι ℝ) (V : Fin k → ι → ℝ) :
    Matrix ι ι ℝ :=
  fun i j => b * r i * A i j - gram V i j / 2

theorem split (V : Fin k → ι → ℝ) (b : ℝ) (r v : ι → ℝ) (A : Matrix ι ι ℝ) :
    2 * (∑ i, 1 * v i * (residual b r A V *ᵥ v) i) + (∑ l, (V l ⬝ᵥ v)^2) =
    2 * b * ∑ i, r i * v i * (A *ᵥ v) i := by
  rw [← gram_sum]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change 2 * (1 * v i * ((b * r i * A i j - gram V i j / 2) * v j)) + _ = _
  ring

/-- The rank, scale and factors may vary with the coefficient. -/
def Fits (r : ι → ℝ) (A : Matrix ι ι ℝ) : Prop :=
  ∃ (b : ℝ) (k : ℕ) (V : Fin k → ι → ℝ), 0 < b ∧
    Dominates (fun _ => 1) (residual b r A V)

theorem Fits.nonneg (h : Fits r A) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ ∑ i, r i * v i * (A *ᵥ v) i := by
  obtain ⟨b,k,V,hb,hD⟩ := h
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * b by positivity)
  rw [← split V]
  exact add_nonneg (mul_nonneg (by norm_num) (hD.nonneg hv))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end
end Theory.KitaevPauli.Ring.ConeSquare
