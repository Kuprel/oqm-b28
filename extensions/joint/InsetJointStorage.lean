import InsetJointEdges

/-!
# The unbounded grid from its finite verification

The fourth coordinate does not contribute at the start of the second
run. Evaluating the padded inequality there at zero recovers the
unpadded form.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

namespace Grid
variable {T : Grid} {e s t : ℝ}

theorem checked_bound (h : T.checked = true) (he : e ∈ Set.Icc (0.08:ℝ) 0.13)
    (hs : s ∈ Radius) (ht : t ∈ Radius) (n m : ℕ) (x u v w : ℝ) :
    (output e n m x u v w)^2 / weight (n+m) ≤
      jump T.field n m (val rate) s t x u v w + (if m = 0 then 1 else 0)*w^2 := by
  have hT : 0 ≤ (T.here n m).test e (s^2) (t^2) x u v w :=
    Cell.inside (use_cell h n m).2 (within n) (within m) he hs ht x u v w
  rw [Patch.test,T.output_here,change_here h] at hT
  have hpos : 0 < ((T.here n m).size:ℝ) := by
    simp only [here,Cell.piece]
    positivity
  have hsiz : ((T.here n m).size:ℝ) ≤ ↑(n+m:ℕ)+2 := by
    simp only [here,Cell.piece]
    exact_mod_cast Nat.add_le_add_right (Nat.add_le_add (located n).2.1 (located m).2.1) 2
  exact price_of_bound hpos hsiz hT

theorem storage (h : T.checked = true) (he : e ∈ Set.Icc (0.08:ℝ) 0.13) :
    Storage T.field e (val rate) := by
  refine ⟨zeroA h,zeroB h,?_⟩
  intro s t hs ht n m x u v w
  by_cases hm : m = 0
  · subst m
    simpa [output,jump,zeroB h,Form.eval] using checked_bound h he hs ht n 0 x u v 0
  · simpa [hm] using checked_bound h he hs ht n m x u v w

end Grid

end
end Theory.KitaevCut.Inset.Joint
