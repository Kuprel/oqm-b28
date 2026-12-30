import RenewalPrefixPair

/-!
# Removing two ends on a finitely supported input

The arguments of section are in physical order, even for the right
end. The empty coefficient tests the cut without a middle word.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {n : ℕ} {u : Series}

def middleOf (p q u : Series) : Series := peel true (reflected q) (peel false p u)

theorem Stops.middleOf (hu : Stops n u) (p q : Series) : Stops n (middleOf p q u) :=
  (hu.peeling false p).peeling _ _

theorem middle_read (hu : Stops n u) (p q : Series) (w : Word) :
    middleOf p q u w = along n u (p ⋆ᵣ letter w ⋆ᵣ q) := (read_split hu _ _ _).symm

theorem middle_root (hu : Stops n u) (p q : Series) :
    middleOf p q u [] = along n u (p ⋆ᵣ q) := by
  rw [middle_read hu,letter,empty_mul]

theorem middle_pair (hu : Stops n u) (p q f : Series) :
    along n (middleOf p q u) f = along n u (p ⋆ᵣ f ⋆ᵣ q) := by
  rw [adjoint_left hu,adjoint_right (hu.peeling _ _),middleOf]

theorem middle_extra (hu : Stops n u) (p q f : Series) :
    peel false f (middleOf p q u) = middleOf (p ⋆ᵣ f) q u := by
  funext w
  rw [middle_read hu,assoc,← assoc f (letter w) q,← middle_pair hu,adjoint_left (hu.middleOf _ _),
    read_letter ((hu.middleOf _ _).peeling _ _)]

theorem middle_peel (hu : Stops n u) (p q f : Series) :
    middleOf f q (peel false p u) = middleOf (p ⋆ᵣ f) q u := by
  funext w
  rw [middle_read (hu.peeling _ _),middle_read hu,assoc,adjoint_left hu]

theorem middle_empty (hu : Stops n u) (p : Series) :
    middleOf p empty u = peel false p u := by
  funext w
  rw [middle_read hu,mul_empty,adjoint_left hu,read_letter (hu.peeling _ _)]

theorem middle_unit (hu : Stops n u) : middleOf empty empty u = u := by
  funext w
  rw [middle_read hu,mul_empty,empty_mul,read_letter hu]

theorem middle_rev (hu : Stops n u) (p q : Series) :
    middleOf (reflected q) (reflected p) (reflected u) = reflected (middleOf p q u) := by
  funext w
  have hl : reflected (letter w) = letter w.reverse := by
    funext t
    rw [reflected,letter_apply,letter_apply]
    by_cases h : w = t.reverse
    · simp [h]
    · have hn : w.reverse ≠ t := by
        intro hx
        rw [← hx,List.reverse_reverse] at h
        exact h rfl
      simp [h,hn]
  rw [middle_read hu.mirror,reflected,middle_read hu,← reflected_along,
    Tree.reflected_mul,Tree.reflected_mul,assoc,twice,twice,twice,hl]

end
end Theory.KitaevCut.Renewal.Ends
