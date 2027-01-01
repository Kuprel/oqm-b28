import InverseConeDefect

/-!
# A weighted row comparison for copositivity
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeWeights
open InverseCone KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {ι : Type} [Fintype ι]

/-- Test a matrix A in the inner product with masses r. The auxiliary
symmetric matrix Z keeps the diagonal and may discard positive
off-diagonal entries. The scaling d can vary between coefficients. -/
def Dominates (r : ι → ℝ) (A : Matrix ι ι ℝ) : Prop :=
  ∃ (Z : Matrix ι ι ℝ) (d : ι → ℝ), (∀ i, 0 < d i) ∧
    (∀ i j, Z i j = Z j i) ∧ (∀ i j, i ≠ j → Z i j ≤ 0) ∧
    (∀ i j, Z i j ≤ r i * A i j + r j * A j i) ∧ (∀ i, 0 ≤ (Z *ᵥ d) i)

theorem pair_comparison {a b c d z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : z ≤ 0 ∨ a = b ∧ c = d) :
    z * b * (c^2/a) + z * a * (d^2/b) ≤ z*c*d + z*d*c := by
  rcases hz with hz|⟨rfl,rfl⟩
  · field_simp
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg (b*c-a*d))]
  field_simp
  exact le_rfl

theorem sum_pairs (f : ι → ι → ℝ) :
    (∑ i, ∑ j, (f i j + f j i)) = 2 * ∑ i, ∑ j, f i j := by
  simp only [Finset.sum_add_distrib,two_mul]
  exact congrArg _ Finset.sum_comm

theorem Dominates.nonneg {r : ι → ℝ} {A : Matrix ι ι ℝ}
    (h : Dominates r A) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ ∑ i, r i * v i * (A *ᵥ v) i := by
  obtain ⟨Z,d,hd,hs,hn,hb,hu⟩ := h
  let f := fun i j => Z i j * d j * (v i ^ 2 / d i)
  let g := fun i j => r i * v i * (A i j * v j)
  have aux (i j : ι) : f i j + f j i ≤ 2 * (g i j + g j i) := by
    unfold f g
    rw [hs j i]
    have w : Z i j ≤ 0 ∨ d i = d j ∧ v i = v j := by
      by_cases he : i = j
      · exact Or.inr ⟨congrArg d he,congrArg v he⟩
      exact Or.inl (hn i j he)
    have b := mul_le_mul_of_nonneg_right (hb i j) (mul_nonneg (hv i) (hv j))
    linarith only [pair_comparison (hd i) (hd j) w,b]
  have one : 0 ≤ ∑ i, ∑ j, f i j := by
    refine Finset.sum_nonneg fun i _ => ?_
    unfold f
    rw [← Finset.sum_mul]
    exact mul_nonneg (hu i) (div_nonneg (sq_nonneg _) (hd i).le)
  have both := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => aux i j
  simp only [← Finset.mul_sum,sum_pairs] at both
  have eq : (∑ i, ∑ j, g i j) = ∑ i, r i * v i * (A *ᵥ v) i := by
    simp only [g,mulVec,dotProduct,Finset.mul_sum]
  linarith only [one,both,eq]

end
end Theory.KitaevPauli.Ring.ConeWeights
