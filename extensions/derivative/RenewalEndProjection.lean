import RenewalStripLetter

/-!
# Conjugating the last-bit projection
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

theorem attach_last (f : Series) (w : Word) (d : Bool) :
    (f ⋆ᵣ y) (w ++ [d]) = if d then f w else 0 := by
  induction w generalizing f with
  | nil =>
    cases d <;> simp [mul,y,put,empty]
  | cons i w ih =>
    rw [List.cons_append,mul,ih]
    have hy : y (i :: (w ++ [d])) = 0 := by
      cases i <;> cases w <;> simp [y,put,empty]
    simp [hy,tailAt]

theorem end_projection (f : Series) : endOne f = fromRight true f ⋆ᵣ y := by
  funext w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i _ =>
    rw [attach_last]
    cases i <;> simp [endOne,fromRight]

theorem project_nonempty {f : Series} (h0 : f [] = 0) :
    proj f = fromRight true f ⋆ᵣ y := by
  simp [proj,h0,end_projection]

theorem strip_project (f : Series) : stripRight (proj f) = fromRight true f := by
  funext w
  have he : empty (w ++ [true]) = 0 := by cases w <;> rfl
  simp [proj,endOne,stripRight,fromRight,he]

theorem strip_run (e : ℝ) (f : Series) :
    stripRight (rightRun e f) =
    (2 : ℝ) • fromRight true f + e • fromRight true (run Renewal.back f) := by
  have h := strip_project f
  rw [← h]
  rfl

theorem coord_add_two (r : ℝ) (f g : Series) :
    coord r (f + g) = coord r f + coord r g := by
  funext w
  simp [coord,_root_.mul_add]

theorem coord_sub_two (r : ℝ) (f g : Series) :
    coord r (f - g) = coord r f - coord r g := by
  funext w
  simp [coord,_root_.mul_sub]

theorem coord_x (r : ℝ) : coord r x = r • x := by
  have he : x = letter [false] := rfl
  rw [he,coord_letter]
  simp

theorem coord_y (r : ℝ) : coord r y = r • y := by
  have he : y = letter [true] := rfl
  rw [he,coord_letter]
  simp

theorem coord_endOne (r : ℝ) (f : Series) :
    coord r (endOne f) = fromRight true (coord r f) ⋆ᵣ y := by
  rw [← end_projection]
  funext w
  simp only [coord,endOne]
  split <;> simp

end
end Theory.KitaevCut.Renewal.Ends
