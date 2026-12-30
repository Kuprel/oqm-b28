import RenewalRepresentation

/-!
# Series represented by the delay coordinates

This specifies the five blocks of the residual representation.
The fourth block is a pair of scalar delays.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
noncomputable section

theorem end_strip (f : Series) : endOne f = stripRight f ⋆ᵣ y := by
  funext w
  induction w using List.reverseRecOn with
  | nil => simp [endOne]
  | append_singleton w i _ =>
    cases i <;> simp [endOne, y, stripRight, append_bit]

theorem strip_proj (f : Series) : stripRight (proj f) = stripRight f := by
  funext w
  have h : empty (w ++ [true]) = 0 := by cases w <;> rfl
  simp [stripRight,proj,endOne,h]

theorem right_hit (f g : Series) (e : ℝ) :
    stripRight ((2:ℝ) • proj f + e • g) =
    (2:ℝ) • stripRight f + e • stripRight g := by
  change (2:ℝ) • stripRight (proj f) + e • stripRight g = _
  rw [strip_proj]

def marked (e : ℝ) (u : Series) := charge e u - e • toggle u

theorem mark_first (e : ℝ) (u : Series) :
    tailAt false (marked e u) = marked e (tailAt false u) + e • toggle (tailAt false u) := by
  rw [marked,tailAt_sub,tailAt_charge0,tailAt_smul,tailAt_toggle0,marked]
  abel

theorem mark_second (e : ℝ) (u : Series) :
    tailAt true (marked e u) = -marked e (tailAt true u) - (e+2) • toggle (tailAt true u) := by
  rw [marked,tailAt_sub,tailAt_charge1,tailAt_smul,tailAt_toggle1,marked]
  module

theorem split_zero (f g : Series) :
    tailAt false (f ⋆ᵣ y ⋆ᵣ g) = tailAt false f ⋆ᵣ y ⋆ᵣ g := by
  rw [tailAt_mul,y_mul]; simp

theorem split_one (f g : Series) :
    tailAt true (f ⋆ᵣ y ⋆ᵣ g) = f [] • g + tailAt true f ⋆ᵣ y ⋆ᵣ g := by
  rw [tailAt_mul,y_mul]; simp

namespace Model
variable {E : Type} [AddCommGroup E] [Module ℝ E] (M : Model E)

def delayY := (-2:ℝ) • (y ⋆ᵣ M.W)
def delayX := (-2:ℝ) • (empty + x ⋆ᵣ M.W)
def interior (e : ℝ) (z : E) :=
  M.read z (M.hit ((2:ℝ) • M.b + e • M.q)) +
  M.read z M.b ⋆ᵣ y ⋆ᵣ (M.delayX + e • M.read M.p M.b) +
  M.read z (M.hit M.b) ⋆ᵣ y ⋆ᵣ M.delayY -
  e • (M.read z M.q ⋆ᵣ y ⋆ᵣ M.W)

theorem interior_nil (e : ℝ) (z : E) :
    M.interior e z [] = 2*M.b (M.T true z) + e*M.q (M.T true z) := by
  simp [interior,hit]

theorem interior_zero (e : ℝ) (z : E) :
    tailAt false (M.interior e z) = M.interior e (M.T false z) := by
  simp only [interior, tailAt_sub, tailAt_add, tailAt_smul, split_zero, read_head]

theorem interior_one (e : ℝ) (z : E) :
    tailAt true (M.interior e z) =
      M.interior e (M.T true z) + M.b (M.T true z) • M.delayY + M.b z • M.delayX +
        M.read (e • (M.b z • M.p - M.q z • M.a)) M.b := by
  simp only [interior, tailAt_sub, tailAt_add, tailAt_smul, split_one, read_head, read_nil,
    hit, LinearMap.comp_apply, read_smul, read_sub,W]
  module

theorem delay_left : tailAt false M.delayY = 0 ∧
    tailAt false M.delayX = (-2:ℝ) • M.W := by
  simp [delayY,delayX,x_mul,y_mul]

theorem delay_right : tailAt true M.delayY = (-2:ℝ) • M.W ∧
    tailAt true M.delayX = 0 := by
  simp [delayY,delayX,x_mul,y_mul]

end Model
end
end Theory.KitaevCut.Renewal.Machine
