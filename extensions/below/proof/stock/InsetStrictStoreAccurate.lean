import InsetStrictStoreError

/-!
# The residual certificate with rounded coefficients
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Finset Guard Matrix
noncomputable section

variable {d : Source} {n : ℕ} {c : Table} {X : Rows}

def totalChange (l : Idx n → ℝ) (a : Bool → Idx n → Idx n → ℝ)
    (X : Rows) (i j : Idx n) : ℝ :=
  l i * l j + Defect.value (gram n X) (a false i) (a false j) +
    Defect.value (gram n X) (a true i) (a true j) - gram n X i j +
    if i = j then 1e-26 else 0

theorem RowsValid.change (h : RowsValid d n c X)
    {l : Idx n → ℝ} {a : Bool → Idx n → Idx n → ℝ}
    (hl : ∀ i, |l i - endAt d i| ≤ 1/2^154)
    (ha : ∀ b i j, |a b i j - letter d b i j| ≤ 1/2^159)
    (i j : Idx n) : |totalChange l a X i j| ≤ 2.001e-33 := by
  have hm (b : Bool) := value_control (I := Idx n) (by simpa [Idx] using h.dim)
    h.gram (h.move b i) (h.move b j) (by norm_num) (by positivity) (ha b i) (ha b j)
  have hp := pair_abs (h.last i) (h.last j) (by norm_num) (hl i) (hl j)
  have hs : |(if i = j then (1e-26:ℝ) else 0) -
      (if i = j then (shift:ℝ)/2^480 else 0)| ≤ 1/2^480 := by
    split
    · exact shift_error
    · norm_num
  have h₁ := abs_le.mp (h.predict i j)
  unfold predicted at h₁
  rw [totalChange,abs_le]
  constructor <;> linarith only [h₁,abs_le.mp (hm false),abs_le.mp (hm true),
    abs_le.mp hp,abs_le.mp hs]

theorem carry_value {I : Type} [Fintype I] (A X : Matrix I I ℝ) (i j : I) :
    Defect.carry A X i j = Defect.value X (A i) (A j) := by
  rw [Defect.carry,Matrix.mul_apply,Defect.value,sum_comm]
  simp only [Matrix.transpose_apply,Matrix.mul_apply,Finset.sum_mul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure Accurate (d : Source) (n : ℕ) (M : Model E) (e : ℝ)
    (axes : Module.Basis (Idx n) ℝ (Vec E)) : Prop where
  start : ∀ i, |axes.equivFun (M.initial e).vec i - beginAt d i| ≤ 1/2^154
  last : ∀ i, |Defect.finish M e (axes i) - endAt d i| ≤ 1/2^154
  move : ∀ b i j, |Defect.row axes ((1.0125:ℝ) • Defect.advance M e b) i j -
    letter d b i j| ≤ 1/2^159

variable {M : Model E} {e : ℝ} {axes : Module.Basis (Idx n) ℝ (Vec E)}

omit [FiniteDimensional ℝ E] in
theorem RowsValid.check (h : RowsValid d n c X) (ac : Accurate d n M e axes) :
    Defect.Checked axes (Defect.advance M e) (Defect.finish M e) (StrictStorage.gram n X)
      1.0125 1e-26 2.001e-33 := by
  intro i j
  rw [Defect.discrepancy,carry_value,carry_value]
  exact h.change ac.last ac.move i j

theorem verified (h : RowsValid d n c X) (en : energyTest d n X = true)
    (ac : Accurate d n M e axes) (he : M.Ends) (hc : M.Contraction 1.0125) :
    M.Test e 1.0125 5.938e-9 := by
  apply Defect.checked_test he hc (by norm_num) (h.check ac)
  · have hd : (Fintype.card (Idx n):ℝ) ≤ 2^13 := by
      exact_mod_cast (show Fintype.card (Idx n) ≤ 2^13 by simpa [Idx] using h.dim)
    linarith
  · exact h.headCost en ac.start

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
