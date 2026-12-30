import InsetStrictStoreDelta

/-!
# Reading the integer inequalities in real units
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Finset Guard Matrix
noncomputable section

abbrev Idx (n : ℕ) := Fin (4*n+2)
def real (z : ℤ) : ℝ := (z : ℝ)/2^160
def gram (n : ℕ) (X : Rows) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.of fun i j => real (coeff X i j)
def row (d : Source) {n : ℕ} (i k : Idx n) := real (m d n i k)
def beginAt (d : Source) {n : ℕ} (i : Idx n) := real (g d n i)
def endAt (d : Source) {n : ℕ} (i : Idx n) := real (f d n i)
def sector (d : Source) {n : ℕ} (i : Idx n) := t d n i

variable {n : ℕ} {d : Source} {c : Table} {X : Rows}

theorem real_abs {z : ℤ} (h : |z| ≤ 2^167) : |real z| ≤ 128 := by
  rw [real,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^160),← Int.cast_abs]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (show |z| ≤ 128 * 2^160 by exact h.trans (by decide))

theorem RowsValid.gram (h : RowsValid d n c X) (i j : Idx n) :
    |StrictStorage.gram n X i j| ≤ 8192 := by
  rw [StrictStorage.gram,Matrix.of_apply,real,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<2^160),← Int.cast_abs]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (show |coeff X i j| ≤ 8192 * 2^160 by exact (h.size i.isLt j.isLt).trans (by decide))

theorem product_real (n : ℕ) (X : Rows) (r : Address → ℤ) (j : Idx n) :
    (product n X r j : ℝ) / 2^320 =
    ∑ i : Idx n, real (r (addr n i)) * gram n X i j := by
  rw [product,← Fin.sum_univ_eq_sum_range,Int.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  simp only [gram,Matrix.of_apply,real,Int.cast_mul]
  ring

theorem cross_real (d : Source) (X : Rows) (i j : Idx n) :
    (cross d n X i j : ℝ) / 2^480 =
      Defect.value (gram n X) (row d i) (row d j) := by
  rw [cross,← Fin.sum_univ_eq_sum_range,Int.cast_sum,Finset.sum_div,Defect.value,sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← Finset.sum_mul,Int.cast_mul]
  have hp := product_real n X (entry d (addr n i)) k
  change _ = (∑ l : Idx n, real (entry d (addr n i) (addr n l)) * gram n X l k) * _
  rw [← hp,row,real]
  ring

theorem cost_real (d : Source) (X : Rows) (n : ℕ) :
    (cost d n X : ℝ) / 2^480 = Defect.value (gram n X) (beginAt d) (beginAt d) := by
  rw [cost,← Fin.sum_univ_eq_sum_range,Int.cast_sum,Finset.sum_div,Defect.value,sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← Finset.sum_mul,Int.cast_mul]
  have hp := product_real n X (front d) k
  change _ = (∑ l : Idx n, real (front d (addr n l)) * gram n X l k) * _
  rw [← hp,beginAt,real]
  ring

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
