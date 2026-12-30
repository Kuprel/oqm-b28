import RenewalShortPeel

/-!
# Peeling an end in a pairing

These identities use only finite sums. In particular neither output
column must be summable when the other input is short.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Transfer Galerkin
noncomputable section

variable {n : ℕ} {u : Series}

theorem along_eq (n : ℕ) (u f : Series) : along n u f = nodes n (u*f) := rfl

theorem add_along (n : ℕ) (u v f : Series) :
    along n (u+v) f = along n u f + along n v f := by
  simp only [along_eq,_root_.add_mul,nodes_add]

theorem smul_along (n : ℕ) (c : ℝ) (u f : Series) :
    along n (c • u) f = c * along n u f := by
  simp only [along_eq,_root_.smul_mul_assoc,nodes_smul]

theorem Stops.lower (h : Stops n u) (f : Series) :
    along (n+1) u f = along n u f := by
  have hu : Stops n (u*f) := by
    intro w hw
    simp [h w hw]
  exact hu.fixed

theorem concat_step (n : ℕ) (u p f : Series) :
    along (n+1) u (p ⋆ᵣ f) = p [] * along (n+1) u f +
      along n (tailAt false u) (tailAt false p ⋆ᵣ f) +
      along n (tailAt true u) (tailAt true p ⋆ᵣ f) := by
  have he (i : Bool) : (fun w => (u * (p ⋆ᵣ f)) (i :: w)) =
      p [] • (fun w => (u*f) (i :: w)) + tailAt i u * (tailAt i p ⋆ᵣ f) := by
    funext w
    simp only [Pi.mul_apply,mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tailAt]
    ring
  rw [along_eq,nodes,he,he]
  simp only [along_eq,nodes_add,nodes_smul,nodes,Pi.mul_apply,mul]
  ring

theorem adjoint_left (h : Stops n u) (p f : Series) :
    along n u (p ⋆ᵣ f) = along n (peel false p u) f := by
  induction n generalizing u p with
  | zero => simp [along_eq,nodes]
  | succ n ih =>
    rw [concat_step,h.next,add_along,add_along,smul_along,
      ((h.bit false false).peeling _ _).lower,((h.bit false true).peeling _ _).lower,
      ← ih (h.bit false false),← ih (h.bit false true)]
    rfl

theorem reflected_nodes (n : ℕ) (f : Series) : nodes n (reflected f) = nodes n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have he (i : Bool) : (fun w => reflected f (i :: w)) = reflected (fromRight i f) := by
      funext w
      simp [reflected,fromRight]
    rw [nodes,he,he,ih,ih,nodes_last]
    rfl

theorem reflected_along (n : ℕ) (u f : Series) :
    along n (reflected u) (reflected f) = along n u f := reflected_nodes n (u*f)

theorem twice (u : Series) : reflected (reflected u) = u := by
  funext w
  simp [reflected]

theorem adjoint_right (h : Stops n u) (p f : Series) :
    along n u (f ⋆ᵣ p) = along n (peel true (reflected p) u) f := by
  rw [← reflected_along n u,Tree.reflected_mul,adjoint_left h.mirror,
    ← reflected_along n (peel true _ _),reverse_peel,twice]

theorem read_split (h : Stops n u) (p q : Series) (w : Word) :
    along n u (p ⋆ᵣ letter w ⋆ᵣ q) =
      peel true (reflected q) (peel false p u) w := by
  rw [adjoint_left h,adjoint_right (h.peeling _ _),
    read_letter ((h.peeling _ _).peeling _ _)]

end
end Theory.KitaevCut.Renewal.Ends
