import RenewalMeet

/-!
# The two orders of peeling

For a short input the two removals commute. Either order computes
the same split column. The weighted action of a one-sided term can
therefore be evaluated without any infinite matching sum.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer Matrix
noncomputable section

variable {n : ℕ} {r : ℝ} {u : Series}

def pre (r : ℝ) (p u : Series) := peel false p (coord r u)
def post (r : ℝ) (q u : Series) := peel true (reflected q) (coord r u)

theorem Stops.pre (hu : Stops n u) (r : ℝ) (p : Series) : Stops n (Ends.pre r p u) :=
  (weighted_stop hu r).peeling _ _

theorem Stops.post (hu : Stops n u) (r : ℝ) (q : Series) : Stops n (Ends.post r q u) :=
  (weighted_stop hu r).peeling _ _

theorem Stops.branch (hu : Stops n u) (r : ℝ) (p q : Series) :
    Stops n (Ends.branch n r u p q) := by
  rw [branch_split hu]
  exact (hu.pre r p).peeling _ _

theorem split_reversed (hu : Stops n u) (r : ℝ) (p q : Series) :
    branch n r u p q = peel false p (post r q u) := by
  funext w
  rw [branch,← read_letter ((hu.post r q).peeling false p),← adjoint_left (hu.post r q),
    post,← adjoint_right (weighted_stop hu r),assoc]

theorem pre_along (hu : Stops n u) (r : ℝ) (p : Series) (w : Word) :
    along n (pre r p u) (letter w) = pre r p u w := read_letter (hu.pre _ _) _

theorem branch_pre (hu : Stops n u) (r : ℝ) (p : Series) :
    branch n r u p empty = pre r p u := by
  funext w
  rw [branch,Renewal.mul_empty,adjoint_left (weighted_stop hu r)]
  exact pre_along hu _ _ _

theorem branch_post (hu : Stops n u) (r : ℝ) (q : Series) :
    branch n r u empty q = post r q u := by
  funext w
  rw [branch,empty_mul,adjoint_right (weighted_stop hu r)]
  exact read_letter (hu.post _ _) _

theorem scaled_output (hu : Stops n u) (hr : r ≠ 0) (c : ℝ) (m : Word → Bool)
    (p q a b : Series) : coord r ((term r c m p q a b).act u) =
    c • (a ⋆ᵣ mask m (branch n r u p q) ⋆ᵣ b) := by
  change coord r (c • (coord r⁻¹ a ⋆ᵣ mask m (ends r p q u) ⋆ᵣ coord r⁻¹ b)) = _
  rw [coord_smul,coord_cat,coord_cat,coord_cancel hr,coord_cancel hr,coord_mask,
    show coord r (ends r p q u) = branch n r u p q from funext (ends_eq hu r p q)]

variable {I J : Type}

theorem scaled_left (hu : Stops n u) (hr : r ≠ 0) (p : I → Series)
    (Y : Matrix I I ℝ) (k : I × I) :
    coord r (((leftPart p Y k).scaled r).act u) =
      Y k.2 k.1 • (p k.1 ⋆ᵣ pre r (p k.2) u) := by
  simp only [leftPart,Part.scaled,scaled_output hu hr,branch_pre hu,mask_open,Renewal.mul_empty]

theorem scaled_right (hu : Stops n u) (hr : r ≠ 0) (q : J → Series)
    (H : Matrix J J ℝ) (k : J × J) :
    coord r (((rightPart q H k).scaled r).act u) =
      H k.2 k.1 • (post r (q k.2) u ⋆ᵣ q k.1) := by
  simp only [rightPart,Part.scaled,scaled_output hu hr,branch_post hu,mask_open,empty_mul]

end
end Theory.KitaevCut.Renewal.Ends
