import ConeSquareGram

/-!
# Weighted residual tests and a single pivot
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

def symmEntry (r : ι → ℝ) (A : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  r i * A i j + r j * A j i

/-- A proposal consists of a symmetric matrix and positive weights on its rows. -/
def Rows (Z : Matrix ι ι ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ i j, Z i j = Z j i) ∧
  (∀ i j, i ≠ j → Z i j ≤ 0) ∧ (∀ i, 0 ≤ (Z *ᵥ w) i)

variable {Z : Matrix ι ι ℝ} {w : ι → ℝ}

theorem fits_of_rows (hb : 0 < b) (V : Fin k → ι → ℝ) (hz : Rows Z w)
    (h : ∀ i j, Z i j ≤ b * symmEntry r A i j - gram V i j) : Fits r A := by
  obtain ⟨hw,hs,hn,hu⟩ := hz
  refine ⟨b,k,V,hb,Z,w,hw,hs,hn,?_,hu⟩
  intro i j
  apply le_trans (h i j)
  simp only [residual,symmEntry,one_mul]
  rw [gram_swap V j i]
  exact le_of_eq (by ring)

theorem fits_of_one (hb : 0 < b) (f : ι → ℝ) (hz : Rows Z w)
    (h : ∀ i j, Z i j ≤ b * symmEntry r A i j - f i * f j) : Fits r A := by
  apply fits_of_rows hb (fun _ : Fin 1 => f) hz
  simpa only [gram,Fin.sum_univ_one]

theorem fits_of_plain (h : Dominates r A) : Fits r A := by
  obtain ⟨Z,w,hw,hs,hn,hb,hu⟩ := h
  apply fits_of_one (by norm_num : (0:ℝ) < 1) (fun _ => 0)
    (show Rows Z w from ⟨hw,hs,hn,hu⟩)
  simpa only [one_mul,zero_mul,sub_zero,symmEntry]

variable [DecidableEq ι]

/-- Keep the pivot diagonal and its nonpositive off-diagonal entries. -/
def pivot (r : ι → ℝ) (A : Matrix ι ι ℝ) (p : ι) (i : ι) : ℝ :=
  if i = p then symmEntry r A i p else min (symmEntry r A i p) 0

/-- The integer algorithm uses this matrix without division. -/
def remainder (r : ι → ℝ) (A : Matrix ι ι ℝ) (p : ι) : Matrix ι ι ℝ :=
  fun i j => symmEntry r A p p * symmEntry r A i j - pivot r A p i * pivot r A p j

omit [Fintype ι] in
theorem remainder_pivot (p i : ι) (h : 0 < symmEntry r A p p) :
    0 ≤ remainder r A p i p := by
  simp only [remainder,pivot,ite_true]
  apply sub_nonneg.mpr
  rw [mul_comm _ (symmEntry r A p p)]
  apply mul_le_mul_of_nonneg_left _ h.le
  split
  · exact le_rfl
  exact min_le_left _ _

theorem fits_of_pivot (p : ι) (hp : 0 < symmEntry r A p p)
    (hz : Rows Z w) (h : ∀ i j, Z i j ≤ remainder r A p i j) : Fits r A :=
  fits_of_one hp (pivot r A p) hz h

end
end Theory.KitaevPauli.Ring.ConeSquare
