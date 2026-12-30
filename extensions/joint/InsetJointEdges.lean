import InsetJointGrid

/-!
# Matching the successor values across cell boundaries
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

namespace Grid
variable {T : Grid}

def here (T : Grid) (n m : ℕ) : Patch :=
  (T (slot n) (slot m)).piece (start (slot n)) (start (slot m)) (offset n) (offset m)

theorem next_A (h : T.checked = true) (n m : ℕ) :
    val (T.here n m).last.a = T.field.A (n+1) m := by
  change val ((T (slot n) (slot m)).atOffset (offset n+1) 0).a =
    val ((T (slot (n+1)) (slot m)).atOffset (offset (n+1)) 0).a
  rcases (located n).2.2.2 with ⟨hs,ho⟩|⟨hs,hd,ho⟩
  · rw [hs,ho]
  · rw [hs,hd,ho,(use_cell h n m).1.2.2.1]
    simp [Cell.atOffset]

theorem next_B (h : T.checked = true) (n m : ℕ) :
    (T.here n m).last.form = T.field.B n (m+1) := by
  change ((T (slot n) (slot m)).atOffset 0 (offset m+1)).form =
    ((T (slot n) (slot (m+1))).atOffset 0 (offset (m+1))).form
  rcases (located m).2.2.2 with ⟨hs,ho⟩|⟨hs,hd,ho⟩
  · rw [hs,ho]
  · obtain ⟨hb,hc,hf⟩ := (use_cell h n m).1.2.2.2
    rw [hs,hd,ho,Node.form,hb,hc,hf]
    simp [Node.form,Cell.atOffset]

theorem change_here (h : T.checked = true) (n m : ℕ) (s t x u v w : ℝ) :
    (T.here n m).change (s^2) (t^2) x u v w =
    jump T.field n m (val rate) s t x u v w + (if m = 0 then 1 else 0)*w^2 := by
  rw [Patch.change,next_A h,next_B h]
  have hh : ((T.here n m).filler:ℝ) = (if m = 0 then 1 else 0) := by
    simp [here,Cell.piece,(located m).2.2.1]
  rw [hh]
  rfl

theorem output_here (T : Grid) (n m : ℕ) (e x u v w : ℝ) :
    e*(u-v) + (T.here n m).p*x + (T.here n m).q*w = output e n m x u v w := by
  simp only [here,Cell.piece,output,(located n).2.2.1,(located m).2.2.1]
  split_ifs <;> simp

end Grid

end
end Theory.KitaevCut.Inset.Joint
