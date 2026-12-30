import InsetStrictStoreRescale

/-!
# Parity restores the two separate letters
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Finset Guard Matrix
noncomputable section

def letter (d : Source) {n : ℕ} (b : Bool) (i j : Idx n) : ℝ :=
  if (sector d i ^^ sector d j) = b then row d i j else 0

def predicted (d : Source) (n : ℕ) (X : Rows) (i j : Idx n) : ℝ :=
  endAt d i * endAt d j +
  Defect.value (gram n X) (letter d false i) (letter d false j) +
  Defect.value (gram n X) (letter d true i) (letter d true j) - gram n X i j +
  if i = j then (shift:ℝ) / 2^480 else 0

variable {n : ℕ} {d : Source} {c : Table} {X : Rows}

theorem RowsValid.even (h : RowsValid d n c X) {i j : Idx n}
    (ht : sector d i ≠ sector d j) : StrictStorage.gram n X i j = 0 := by
  rw [StrictStorage.gram,Matrix.of_apply,real,h.parity i.isLt j.isLt ht]
  simp

theorem RowsValid.none (h : RowsValid d n c X) {i : Idx n} (ht : sector d i = false) :
    endAt d i = 0 := by
  rw [endAt,real,f,(h.ends i.isLt).2.2 ht]
  simp

theorem RowsValid.join (h : RowsValid d n c X) (i j : Idx n) :
    Defect.value (StrictStorage.gram n X) (letter d false i) (letter d false j) +
    Defect.value (StrictStorage.gram n X) (letter d true i) (letter d true j) =
    if sector d i = sector d j then Defect.value (StrictStorage.gram n X) (row d i) (row d j)
    else 0 := by
  unfold Defect.value
  rw [← sum_add_distrib]
  split <;> rename_i he
  · apply sum_congr rfl
    intro k _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    by_cases hv : sector d k = sector d l
    · simp only [letter,he,hv]
      cases (sector d j ^^ sector d l) <;> simp
    · simp [h.even hv]
  · apply sum_eq_zero
    intro k _
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro l _
    by_cases hv : sector d k = sector d l
    · cases h₁ : sector d i <;> cases h₂ : sector d j <;> cases h₃ : sector d l <;>
        simp [letter,hv,h₁,h₂,h₃] <;> simp [h₁,h₂] at he
    · simp [h.even hv]

theorem RowsValid.predict (h : RowsValid d n c X) (i j : Idx n) :
    |predicted d n X i j| ≤ 1/2^110 := by
  rw [predicted,add_assoc (_ * _),h.join]
  by_cases he : sector d i = sector d j
  · rw [ite_eq_left he,← cross_real]
    have h₁ : |(defect d n X i j:ℝ)| ≤ 2^370 := by
      exact_mod_cast h.tight i.isLt j.isLt he
    have hr : |(defect d n X i j:ℝ) / 2^480| ≤ 1/2^110 := by
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^480)]
      exact (div_le_div_of_nonneg_right h₁ (by positivity : (0:ℝ)≤2^480)).trans (by norm_num)
    convert hr using 2
    simp only [endAt,real,StrictStorage.gram,Matrix.of_apply,defect,Int.cast_add,Int.cast_sub,
      Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ite,Int.cast_zero,Fin.val_inj]
    split <;> ring
  · have h₁ : i ≠ j := fun h' => he (congrArg _ h')
    have ht : endAt d i * endAt d j = 0 := by
      cases hi : sector d i <;> cases hj : sector d j
      · exact mul_eq_zero_of_left (h.none hi) _
      · exact mul_eq_zero_of_left (h.none hi) _
      · exact mul_eq_zero_of_right _ (h.none hj)
      · exact (he (hi.trans hj.symm)).elim
    simp [he,h₁,h.even he,ht]

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
