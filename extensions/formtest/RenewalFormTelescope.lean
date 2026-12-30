import RenewalFormIdentity

/-!
# Moving a boundary monomial into the unrestricted sum

Both the first and the last bit give a telescoping identity. These
may be used to change a symbol before comparing its matrix entries.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

def shift (d i : Bool) (p q a b : Series) : Expr :=
  if d then openMono p (letter [i] ⋆ᵣ q) a (letter [i] ⋆ᵣ b)
  else openMono (p ⋆ᵣ letter [i]) q (a ⋆ᵣ letter [i]) b

def telescoping (d : Bool) (p q a b : Series) : Expr :=
  openMono p q a b - shift d false p q a b - shift d true p q a b -
    fixedMono none none p q a b

variable {n : ℕ} {u : Series}

theorem shift_eval (hu : Stops n u) (d i : Bool) (p q a b : Series) :
    evaluate n u (shift d i p q a b) =
    nodes n (takeBit d i (middleOf p q u * middleOf a b u)) := by
  cases d
  · change evaluate n u (openMono _ _ _ _) = _
    rw [open_mono hu,segment,clip_false,along_one (hu.middleOf _ _),← first_middle hu,← first_middle hu]
    rfl
  · change evaluate n u (openMono _ _ _ _) = _
    rw [open_mono hu,segment,clip_false,along_one (hu.middleOf _ _),← final_middle hu,← final_middle hu]
    rfl

theorem shift_zero (hu : Stops n u) (d : Bool) (p q a b : Series) :
    evaluate n u (telescoping d p q a b) = 0 := by
  have hf : Stops n (middleOf p q u * middleOf a b u) := by
    intro w hw
    simp [(hu.middleOf p q) w hw]
  rw [telescoping,map_sub,map_sub,map_sub,open_mono hu,segment,clip_false,
    along_one (hu.middleOf _ _),along_eq,shift_eval hu,shift_eval hu,fixed_mono,← hf.fixed]
  cases d
  · rw [nodes]
    simp only [takeBit,nearby,atWord]
    unfold tailAt
    simp only [Pi.mul_apply]
    ring
  · rw [nodes_last]
    simp only [takeBit,nearby,atWord]
    unfold fromRight
    simp only [Pi.mul_apply]
    ring

structure Shift where
  right : Bool
  p : Series
  q : Series
  a : Series
  b : Series
  coeff : ℝ

def move {M : Type} [Fintype M] (t : M → Shift) : Expr :=
  ∑ k, (t k).coeff • telescoping (t k).right (t k).p (t k).q (t k).a (t k).b

theorem move_zero {M : Type} [Fintype M] (hu : Stops n u) (t : M → Shift) :
    evaluate n u (move t) = 0 := by
  simp [move,shift_zero hu]

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
