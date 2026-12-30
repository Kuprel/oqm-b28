import InsetGuardCore

/-!
# Joining consecutive ranges of row tests
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Guard
open KitaevCheck

theorem join (f : ℕ → Bool) (a b c : ℕ)
    (l : every (fun j => f (j + a)) b = true)
    (r : every (fun j => f (j + (a+b))) c = true) :
    every (fun j => f (j+a)) (b+c) = true := by
  rw [every_eq] at l r ⊢
  intro i hi
  by_cases left : i < b
  · exact l _ left
  have w := r (i-b) (by omega)
  rw [show i-b+(a+b)=i+a by omega] at w
  exact w

theorem complete (f : ℕ → Bool) (n : ℕ)
    (h : every (fun j => f (j + 0)) n = true) : ∀ i < n, f i = true := by
  rw [every_eq] at h
  exact h

end Theory.KitaevCut.Inset.Machine.Guard
