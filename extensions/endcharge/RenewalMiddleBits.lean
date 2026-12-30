import RenewalTripleCharge

/-!
# The first and last bit of a middle word

The operators touch a single bit. Moving that bit into the
corresponding end keeps the new test in the same class of forms.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {n : ℕ} {u v f : Series}

theorem first_middle (hu : Stops n u) (p q : Series) (d : Bool) :
    tailAt d (middleOf p q u) = middleOf (p ⋆ᵣ letter [d]) q u := by
  funext w
  rw [tailAt,middle_read hu,middle_read hu,letter_cons,assoc,assoc]

theorem final_middle (hu : Stops n u) (p q : Series) (d : Bool) :
    fromRight d (middleOf p q u) = middleOf p (letter [d] ⋆ᵣ q) u := by
  funext w
  rw [fromRight,middle_read hu,middle_read hu,letter_append,assoc]

theorem along_first (hf : Stops n f) (g : Series) :
    along n g (toggle f) =
      along n (tailAt false g) (tailAt true f) +
      along n (tailAt true g) (tailAt false f) := by
  rw [along_swap,← hf.toggle.lower,along_next,tailAt_toggle0,tailAt_toggle1,
    toggle_nil,along_swap _ (tailAt true f),
    along_swap _ (tailAt false f)]
  ring

theorem Stops.oneEnd (hf : Stops n f) : Stops n (endOne f) := by
  intro w hw
  simp [endOne,hf w hw]

theorem along_final (hf : Stops n f) (g : Series) :
    along n g (endOne f) = along n (fromRight true g) (fromRight true f) := by
  have hh (d : Bool) : fromRight d (endOne f) = if d then fromRight d f else 0 := by
    funext w
    cases d <;> simp [fromRight,endOne]
  have last (p q : Series) : along (n+1) p q = p [] * q [] +
      along n (fromRight false p) (fromRight false q) +
      along n (fromRight true p) (fromRight true q) := nodes_last n (p*q)
  rw [along_swap,← hf.oneEnd.lower,last,hh,hh,along_swap _ (fromRight true g)]
  simp [endOne_nil,along_eq,node_sum]

theorem toggle_clip (f : Series) : toggle (clip true f) = 0 := by
  rw [clip_true,letter,toggle_smul,toggle_empty,smul_zero]

theorem endOne_clip (f : Series) : endOne (clip true f) = 0 := by
  funext w
  cases w <;> simp [clip_true,endOne,letter,empty]

theorem clip_at (z : Bool) (f : Series) : clip z f [] = f [] := by
  cases z <;> rfl

end
end Theory.KitaevCut.Renewal.Ends
