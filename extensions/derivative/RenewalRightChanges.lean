import RenewalDerivativeLists

/-!
# The seven right-hand contributions in physical order

The first two terms strip a one, with or without first stripping
zeros. In the sixth term the projection onto a final one removes
the last letter and appends it again before applying the output.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {r : ℝ} {u : Series} {n : ℕ}

theorem peel_empty_right (hu : Stops n u) : peel true empty u = u := by
  rw [reverse_peel,peel_unit hu.mirror,twice]

theorem right_expand (e r : ℝ) (V u : Series) :
    sideSum (rightList e r V) true u =
      (2/r) • peel true y u +
      ((e/r) • peel true (zeroStrip r ⋆ᵣ y) u +
      ((-2*r) • (peel true empty u ⋆ᵣ y) +
      ((e*r) • (peel true empty u ⋆ᵣ y ⋆ᵣ coord r (leftRun V)) +
      ((-2*r^2) • (peel true empty u ⋆ᵣ y ⋆ᵣ x ⋆ᵣ coord r V) +
      ((-2*r) • (peel true y u ⋆ᵣ y ⋆ᵣ y ⋆ᵣ coord r V) +
        (-e*r) • (peel true (zeroStrip r) u ⋆ᵣ y ⋆ᵣ coord r V)))))) := by
  simp [sideSum,Fin.sum_univ_succ,rightList,Substitution.applyTo,Renewal.mul_empty]

set_option maxHeartbeats 600000 in
theorem right_change (hu : Stops n u) (h0 : u [] = 0) (hr : r ≠ 0) (e : ℝ) (V : Series) :
    sideSum (rightList e r V) true (coord r u) = coord r (rightChange e V u) := by
  rw [right_expand,peel_y_right hu,peel_strip_one_right hu hr,
    peel_empty_right (weighted_stop hu r),peel_strip_back hr,rightChange,strip_run,rightRun,
    project_nonempty h0]
  simp only [coord_sub_two,coord_add_two,coord_smul,coord_cat,coord_x,coord_y,
    Renewal.add_mul,Renewal.mul_smul,Renewal.smul_mul,smul_smul,assoc]
  funext w
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  field_simp
  ring

theorem derivative_list (hu : Stops n u) (h0 : u [] = 0) (hr : r ≠ 0) (e : ℝ) (V : Series) :
    coord r (derivG e V u) =
    plus e (coord r u) + boundaryAct (leftList e r V) (rightList e r V) (coord r u) := by
  rw [derivative_changes,coord_add_two,coord_plus,coord_add_two,boundaryAct,
    left_change hu hr,right_change hu h0 hr]

end
end Theory.KitaevCut.Renewal.Ends
