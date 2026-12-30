import RenewalMiddleCancellation

/-!
# Length weights commute with the charge
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

theorem coord_toggle (r : ℝ) (u : Series) : coord r (toggle u) = toggle (coord r u) := by
  funext w
  cases w <;> simp [coord,toggle]

theorem coord_charge (e r : ℝ) (u : Series) :
    coord r (charge e u) = charge e (coord r u) := by
  funext w
  change r ^ w.length * charge e u w = _
  induction w generalizing u with
  | nil => simp
  | cons i w ih =>
    have hh (d : Bool) :
        charge e (tailAt d (coord r u)) w = r * (r ^ w.length * charge e (tailAt d u) w) := by
      rw [coord_tail,charge_smul,Pi.smul_apply,smul_eq_mul,ih]
    have ht :
        toggle (tailAt true (coord r u)) w = r * (r ^ w.length * toggle (tailAt true u) w) := by
      rw [coord_tail,toggle_smul,Pi.smul_apply,smul_eq_mul,← coord_toggle,coord]
    cases i <;> simp only [charge,hh,ht,coord,List.length_cons,pow_succ] <;> ring

theorem coord_plus (e r : ℝ) (u : Series) : coord r (plus e u) = plus e (coord r u) := by
  have add (f g : Series) : coord r (f+g) = coord r f + coord r g := by
    funext w
    simp [coord,_root_.mul_add]
  rw [plus,add,coord_charge,coord_smul,coord_toggle,plus]

end
end Theory.KitaevCut.Renewal.Ends
