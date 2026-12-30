import RenewalEndProjection

/-!
# Explicit one-sided lists for the derivative

Four terms act on the left and seven on the right. Coefficients
already include the change of length weights. The negative multiple
of the left multiplier will be added separately.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

def leftChange (e : ℝ) (V u : Series) : Series :=
  (-e) • tailAt true (leftRun u) +
  e • (V ⋆ᵣ y ⋆ᵣ leftRun u) - rightRun e V ⋆ᵣ y ⋆ᵣ u -
  (2 : ℝ) • (V ⋆ᵣ y ⋆ᵣ x ⋆ᵣ u)

def rightChange (e : ℝ) (V u : Series) : Series :=
  stripRight (rightRun e u) - (2 : ℝ) • (u ⋆ᵣ y) +
  e • (u ⋆ᵣ y ⋆ᵣ leftRun V) - (2 : ℝ) • (u ⋆ᵣ y ⋆ᵣ x ⋆ᵣ V) -
  rightRun e u ⋆ᵣ y ⋆ᵣ V

theorem derivative_changes (e : ℝ) (V u : Series) :
    derivG e V u = plus e u + (leftChange e V u + rightChange e V u) := by
  unfold derivG base bil leftChange rightChange
  rw [neg_smul]
  abel

def leftList (e r : ℝ) (V : Series) : Fin 4 → Substitution :=
  ![⟨-e/r,zeroStrip r ⋆ᵣ y,empty⟩,
    ⟨e*r,zeroStrip r,coord r V ⋆ᵣ y⟩,
    ⟨-r,empty,coord r (rightRun e V) ⋆ᵣ y⟩,
    ⟨-2*r^2,empty,coord r V ⋆ᵣ y ⋆ᵣ x⟩]

def rightList (e r : ℝ) (V : Series) : Fin 7 → Substitution :=
  ![⟨2/r,y,empty⟩,
    ⟨e/r,zeroStrip r ⋆ᵣ y,empty⟩,
    ⟨-2*r,empty,y⟩,
    ⟨e*r,empty,y ⋆ᵣ coord r (leftRun V)⟩,
    ⟨-2*r^2,empty,y ⋆ᵣ x ⋆ᵣ coord r V⟩,
    ⟨-2*r,y,y ⋆ᵣ y ⋆ᵣ coord r V⟩,
    ⟨-e*r,zeroStrip r,y ⋆ᵣ coord r V⟩]

variable {r : ℝ} {u : Series} {n : ℕ}

theorem left_expand (e r : ℝ) (V u : Series) :
    sideSum (leftList e r V) false u =
      (-e/r) • peel false (zeroStrip r ⋆ᵣ y) u +
      ((e*r) • (coord r V ⋆ᵣ y ⋆ᵣ peel false (zeroStrip r) u) +
      ((-r) • (coord r (rightRun e V) ⋆ᵣ y ⋆ᵣ peel false empty u) +
        (-2*r^2) • (coord r V ⋆ᵣ y ⋆ᵣ x ⋆ᵣ peel false empty u))) := by
  simp [sideSum,Fin.sum_univ_succ,leftList,Substitution.applyTo,assoc]

theorem left_change (hu : Stops n u) (hr : r ≠ 0) (e : ℝ) (V : Series) :
    sideSum (leftList e r V) false (coord r u) = coord r (leftChange e V u) := by
  rw [left_expand,peel_strip_one hu hr,peel_strip hr,peel_unit (weighted_stop hu r)]
  simp only [leftChange,coord_sub_two,coord_add_two,coord_smul,coord_cat,coord_x,coord_y,
    Renewal.mul_smul,Renewal.smul_mul,smul_smul]
  funext w
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  field_simp
  ring

end
end Theory.KitaevCut.Renewal.Ends
