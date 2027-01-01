import KinkCharge

/-!
# The constant direction and its orthogonal complement decouple
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.Kink
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem edge_dup (x : V n) (y : V (n+1)) :
    edge (dup n x) y = 2 * edge x (avg n y) := by
  cases n with
  | zero =>
    rw [edge_more,scalar,scalar,edge_zero]
    change x () * y (Sum.inr ()) + x () * y (Sum.inl ()) =
      2 * (x () * ((y (Sum.inl ()) + y (Sum.inr ())) / 2))
    ring
  | succ n =>
    rw [edge_more,edge_more,mul_add]
    exact congrArg₂ (· + ·) (adjoint n (x ∘ Sum.inl) (y ∘ Sum.inr))
      (adjoint n (x ∘ Sum.inr) (y ∘ Sum.inl))

theorem base_dup (x : V n) (y : V (n+1)) :
    base (dup n x) y = 2 * base x (avg n y) := by
  induction n with
  | zero =>
    rw [base_more,base_zero,pin_zero,base_zero]
    change x () * y (Sum.inl ()) + x () * y (Sum.inr ()) =
      2 * (x () * ((y (Sum.inl ()) + y (Sum.inr ())) / 2))
    ring
  | succ n ih =>
    rw [base_more,base_more x,mul_add]
    apply congrArg₂ (· + ·)
    · exact ih (x ∘ Sum.inl) (y ∘ Sum.inl)
    · change pin (dup n (x ∘ Sum.inr)) (y ∘ Sum.inr) =
        2 * pin (x ∘ Sum.inr) (avg n (y ∘ Sum.inr))
      rw [pin,edge_dup,ih,pin]
      ring

theorem pin_dup (x : V n) (y : V (n+1)) :
    pin (dup n x) y = 2 * pin x (avg n y) := by
  rw [pin,base_dup,edge_dup,pin]
  ring

def high {n : ℕ} (y : V (n+1)) : V (n+1) := y - dup n (avg n y)

theorem pin_sub (x y z : V n) : pin x (y-z) = pin x y - pin x z := by
  simp only [pin,edge,base,mulVec_sub,dotProduct_sub]
  ring

theorem pin_split (y : V (n+1)) :
    pin y y = 2 * pin (avg n y) (avg n y) + pin (high y) (high y) := by
  rw [high,pin_sub,pin_symm (y - _) y,pin_symm (y - _) (dup n _),pin_sub,pin_sub,
    pin_symm y (dup n _),pin_dup,pin_dup,left]
  ring

theorem pin_one (y : V 1) :
    pin y y = ((y (Sum.inl ()) + y (Sum.inr ()))^2 -
      3 * (y (Sum.inl ()) - y (Sum.inr ()))^2) / 2 := by
  rw [pin,edge_more,base_more,base_zero,pin_zero,scalar,scalar]
  ring!

end
end Theory.KitaevCut.Kink
