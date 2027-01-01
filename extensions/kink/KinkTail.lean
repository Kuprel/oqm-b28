import OneFieldTest

/-!
# Projection of the last bit onto the constant direction
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.Kink
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

abbrev V (n : ℕ) := Cube n → ℝ

noncomputable def dup : ∀ n, V n → V (n+1)
  | 0, v => fun _ => v ()
  | n+1, v => Sum.elim (dup n (v ∘ Sum.inl)) (dup n (v ∘ Sum.inr))

noncomputable def avg : ∀ n, V (n+1) → V n
  | 0, y => fun _ => (y (Sum.inl ()) + y (Sum.inr ())) / 2
  | n+1, y => Sum.elim (avg n (y ∘ Sum.inl)) (avg n (y ∘ Sum.inr))

theorem left (n : ℕ) (x : V n) : avg n (dup n x) = x := by
  induction n with
  | zero =>
    funext i
    cases i
    simp [avg, dup]
  | succ n ih =>
    rw [avg, dup]
    change Sum.elim (avg n (dup n (x ∘ Sum.inl))) (avg n (dup n (x ∘ Sum.inr))) = x
    rw [ih, ih]
    funext i
    cases i <;> rfl

theorem byFirst {n : ℕ} (x y : V (n+1)) :
    x ⬝ᵥ y = (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) :=
  dot_sum x y

theorem scalar (x y : V 0) : x ⬝ᵥ y = x () * y () := by
  exact (Fintype.sum_unique (fun i : Unit => x i * y i))

theorem adjoint (n : ℕ) (x : V n) (y : V (n+1)) :
    dup n x ⬝ᵥ y = 2 * (x ⬝ᵥ avg n y) := by
  induction n with
  | zero =>
    rw [byFirst,scalar,scalar,scalar]
    change x () * y (Sum.inl ()) + x () * y (Sum.inr ()) =
      2 * (x () * ((y (Sum.inl ()) + y (Sum.inr ())) / 2))
    ring
  | succ n ih =>
    rw [byFirst, byFirst x, mul_add]
    exact congrArg₂ (· + ·) (ih (x ∘ Sum.inl) (y ∘ Sum.inl))
      (ih (x ∘ Sum.inr) (y ∘ Sum.inr))

theorem norm (n : ℕ) (x z : V n) :
    dup n x ⬝ᵥ dup n z = 2 * (x ⬝ᵥ z) := by rw [adjoint, left]

theorem orthog (n : ℕ) (x : V n) (y : V (n+1)) :
    dup n x ⬝ᵥ (y - dup n (avg n y)) = 0 := by
  rw [dotProduct_sub,norm,adjoint,sub_self]

end
end Theory.KitaevCut.Kink
