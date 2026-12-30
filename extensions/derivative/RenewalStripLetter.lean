import RenewalStripCoordinates

/-!
# Removing a single one before or after a strip
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {n : ℕ} {r : ℝ} {u : Series}

theorem peel_zero (d : Bool) (u : Series) : peel d 0 u = 0 := by
  funext w
  simp [peel,remove_zero_input]

theorem peel_one (hu : Stops n u) : peel false y u = tailAt true u := by
  have h := hu.increase (Nat.le_succ n)
  have hh : Stops n (tailAt true u) := h.bit false true
  rw [h.next,y,tailAt_put,tailAt_put]
  simp [peel_zero,peel_unit hh,takeBit]

theorem peel_one_right (hu : Stops n u) : peel true y u = fromRight true u := by
  rw [reverse_peel,peel_one hu.mirror]
  funext w
  simp [reflected,tailAt,fromRight]

theorem peel_product (hu : Stops n u) (d : Bool) (p q : Series) :
    peel d (p ⋆ᵣ q) u = peel d q (peel d p u) := by
  have ho {f : Series} (hf : Stops n f) (a b : Series) :
      peel false (a ⋆ᵣ b) f = peel false b (peel false a f) := by
    rw [← middle_empty hf,← middle_peel hf,middle_empty (hf.peeling _ _)]
  cases d
  · exact ho hu p q
  · rw [reverse_peel,reverse_peel,reverse_peel,twice,ho hu.mirror]

theorem peel_strip_one (hu : Stops n u) (hr : r ≠ 0) :
    peel false (zeroStrip r ⋆ᵣ y) (coord r u) = r • coord r (tailAt true (leftRun u)) := by
  have hw := weighted_stop hu r
  rw [peel_product hw,peel_one (hw.peeling _ _),peel_strip hr,coord_tail]

theorem coord_last (r : ℝ) (u : Series) (i : Bool) :
    fromRight i (coord r u) = r • coord r (fromRight i u) := by
  funext w
  simp [fromRight,coord,pow_succ]
  ring

theorem peel_strip_one_right (hu : Stops n u) (hr : r ≠ 0) :
    peel true (zeroStrip r ⋆ᵣ y) (coord r u) =
      r • coord r (fromRight true (run Renewal.back u)) := by
  have hw := weighted_stop hu r
  rw [peel_product hw,peel_one_right (hw.peeling _ _),peel_strip_back hr,coord_last]

theorem peel_y_right (hu : Stops n u) (r : ℝ) :
    peel true y (coord r u) = r • coord r (fromRight true u) := by
  rw [peel_one_right (weighted_stop hu r),coord_last]

end
end Theory.KitaevCut.Renewal.Ends
