import RenewalRightChanges

/-!
# A representation of the shifted derivative

The list on the left contains the four derivative terms and the
entries of the left multiplier, with scale minus eta. No identity
involving the derivative is required of the certificate.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I]
variable {r : ℝ} {u : Series} {n : ℕ}

def minusShift (m : Model I J) (η : ℝ) (k : I × I) : Substitution :=
  ⟨-η * m.Y k.2 k.1,m.data.a.col true k.2,m.data.a.col true k.1⟩

def shiftedList (m : Model I J) (e r η : ℝ) (V : Series) : Fin 4 ⊕ (I × I) → Substitution :=
  Sum.elim (leftList e r V) (minusShift m η)

def reverseList (e r : ℝ) (V : Series) (i : Fin 7) : Substitution :=
  { rightList e r V i with coeff := -(rightList e r V i).coeff }

theorem shift_value (m : Model I J) (η : ℝ) (u : Series) :
    sideSum (minusShift m η) false u = (-η) • m.leftValue u := by
  simp only [sideSum,Model.leftValue,Finset.smul_sum,minusShift,Substitution.applyTo,
    Bool.false_eq_true,↓reduceIte,smul_smul]

theorem shifted_value (m : Model I J) (e r η : ℝ) (V u : Series) :
    sideSum (shiftedList m e r η V) false u =
    sideSum (leftList e r V) false u + (-η) • m.leftValue u := by
  rw [← shift_value,sideSum,Fintype.sum_sum_type]
  rfl

theorem signed_right (e r : ℝ) (V u : Series) :
    sideSum (reverseList e r V) true u = -sideSum (rightList e r V) true u := by
  simp only [sideSum,reverseList,Substitution.applyTo,neg_smul,Finset.sum_neg_distrib]

theorem displayed (m : Model I J) (hr : r ≠ 0) (e : ℝ) (c : Row) (V : Series) :
    m.Displays e r c V (shiftedList m e r c.η V) (rightList e r V) := by
  intro n u hu hs
  rw [derivative_list hu hs.empty hr,boundaryAct,boundaryAct,shifted_value,neg_smul]
  abel

end
end Theory.KitaevCut.Renewal.Ends
