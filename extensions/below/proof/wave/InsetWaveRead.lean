import InsetWaveEdges

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


open Galerkin
variable {a : Rotor} (m : ℕ)

theorem grow_ext (l : Bool) {f g : Series} (he : f [] = g [])
    (hf : ∀ w, f (grow l false w) = g (grow l false w))
    (ht : ∀ w, f (grow l true w) = g (grow l true w)) :
    f = g := by
  funext w
  cases l
  · cases w with
    | nil => exact he
    | cons d w => cases d
                  · exact hf w
                  · exact ht w
  · induction w using List.reverseRecOn with
    | nil => exact he
    | append_singleton w i _ =>
      cases i
      · exact hf w
      · exact ht w

theorem empty_grow (l d : Bool) (w : Word) : empty (grow l d w) = 0 := by
  cases l <;> cases w <;> rfl

theorem vacuum_aux (a : Rotor) : a.field m 4 = empty := by
  apply grow_ext a.left
  · norm_num [field_nil,start]
  · intro w; rw [vanish_false,empty_grow]
  · intro w; rw [vanish_true,empty_grow]

theorem Ready.start_left (h : a.Ready) (hl : a.left = true) :
    a.field m 0 = a.r.val • (coord a.r.val (value a.v) ⋆ᵣ y) := by
  apply grow_ext a.left
  · norm_num [field_nil,start]
  · intro w; rw [choose_false];simp [grow,hl,y,append_bit]
  · intro w; rw [choose_true m h];simp [grow,hl,y,append_bit]

theorem Ready.project_left (h : a.Ready) (hl : a.left = true) :
    a.field m 1 = coord a.r.val (proj (value a.v)) := by
  apply grow_ext a.left
  · norm_num [field_nil,start,hl,h.mass,coord,proj,endOne]
  · intro w
    rw [baseL_false m hl]
    simp only [coord,proj,Pi.add_apply,Pi.smul_apply,empty_grow]
    simp [grow,hl,endOne]
  · intro w
    rw [baseL_true m h hl]
    simp only [coord,proj,Pi.add_apply,Pi.smul_apply,empty_grow]
    simp [grow,hl,endOne,stripRight,pow_succ]
    ring

theorem Ready.output_left (h : a.Ready) (hl : a.left = true) :
    a.field m 2 = a.r.val • (coord a.r.val (rightRun eps.val (value a.v)) ⋆ᵣ y) +
      (2*a.r.val^2) • (coord a.r.val (value a.v) ⋆ᵣ y ⋆ᵣ x) := by
  apply grow_ext a.left
  · norm_num [field_nil,start]
  · intro w
    rw [termL_false m hl,h.start_left m hl,← Inset.assoc]
    simp [grow,hl,x,y,append_bit]
    ring
  · intro w
    rw [termL_true m h hl,h.project_left m hl,← Inset.assoc]
    simp [grow,hl,x,y,append_bit,coord,rightRun]
    ring

theorem Ready.start_right (h : a.Ready) (hl : a.left = false) :
    a.field m 0 = a.r.val • (y ⋆ᵣ coord a.r.val (value a.v)) := by
  apply grow_ext a.left
  · norm_num [field_nil,start]
  · intro w; rw [choose_false];simp [grow,hl,y_mul,put]
  · intro w; rw [choose_true m h];simp [grow,hl,y_mul,put]

theorem Ready.project_right (h : a.Ready) (hl : a.left = false) :
    a.field m 1 = empty + a.r.val • (x ⋆ᵣ coord a.r.val (value a.v)) := by
  apply grow_ext a.left
  · norm_num [field_nil,start,hl]
  · intro w; rw [baseR_false m h hl];simp [grow,hl,x_mul,put,empty]
  · intro w; rw [baseR_true m hl];simp [grow,hl,x_mul,put,empty]

theorem Ready.output_right (h : a.Ready) (hl : a.left = false) :
    a.field m 2 = (eps.val*a.r.val) • (y ⋆ᵣ coord a.r.val (leftRun (value a.v))) -
      (2*a.r.val) • y - (2*a.r.val^2) • (y ⋆ᵣ x ⋆ᵣ coord a.r.val (value a.v)) := by
  apply grow_ext a.left
  · norm_num [field_nil,start]
  · intro w;rw [termR_false m hl];simp [grow,hl,y,put]
  · intro w;rw [termR_true m h hl,h.project_right m hl]
    simp [grow,hl,y,put]
    ring

theorem Ready.repeat_right (h : a.Ready) (hl : a.left = false) :
    a.field m 3 = a.r.val • (y ⋆ᵣ y ⋆ᵣ coord a.r.val (value a.v)) := by
  apply grow_ext a.left
  · norm_num [field_nil,start]
  · intro w;rw [repeatR_false m hl];simp [grow,hl,y,put]
  · intro w;rw [repeatR_true m hl,h.start_right m hl];simp [grow,hl,y,put]

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
