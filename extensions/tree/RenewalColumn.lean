import RenewalTreeBound

/-!
# Column representations and the prefixes of a product

A state describes a whole column of coefficients. The action of a
transition appends one letter to the word indexing a coefficient.
Each new input at a vertex injects a multiple of one of two columns.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Tree
noncomputable section

def lastAt (i : Bool) (f : Series) : Series := fun w => f (w ++ [i])

theorem lastAt_add (i : Bool) (f g : Series) :
    lastAt i (f+g) = lastAt i f + lastAt i g := rfl

theorem lastAt_sub (i : Bool) (f g : Series) :
    lastAt i (f-g) = lastAt i f - lastAt i g := rfl

theorem lastAt_smul (i : Bool) (c : ℝ) (f : Series) :
    lastAt i (c • f) = c • lastAt i f := rfl

def cross (f g : Series) (v : Word) : Series :=
  fun w => ((fun t => f (w++t)) ⋆ᵣ g) v

theorem cross_root {g : Series} (f : Series) (hg : g [] = 0) : cross f g [] = 0 := by
  funext w
  simp [cross,hg]

theorem cross_step (i : Bool) (f g : Series) (v : Word) :
    cross f g (i::v) = g (i::v) • f + lastAt i (cross f g v) := by
  funext w
  simp [cross, lastAt, mul, mul_comm]
  rfl

theorem cross_emit (f g : Series) (v : Word) :
    cross f g v [] = (f ⋆ᵣ g) v := rfl

structure Column (E : Type) [AddCommGroup E] [Module ℝ E] (f : Series) where
  read : E →ₗ[ℝ] Series
  step : Bool → E →ₗ[ℝ] E
  b : E
  q : E
  start : read b = f
  zeros : read q = run back f
  shift : ∀ (i : Bool) (z : E), read (step i z) = lastAt i (read z)

theorem end_last (f : Series) : endOne f = lastAt true f ⋆ᵣ y := by
  funext w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i =>
    rw [y, append_bit]
    cases i <;> simp [endOne,lastAt]

theorem proj_last (f : Series) :
    proj f = lastAt true f ⋆ᵣ y + f [] • empty := by rw [proj,end_last]

theorem reflected_mul (f g : Series) :
    reflected (f ⋆ᵣ g) = reflected g ⋆ᵣ reflected f := by
  have main (i : Bool) (u v : Series) (w : Word) :
      (u ⋆ᵣ v) (w++[i]) = v [] * u (w++[i]) + (u ⋆ᵣ lastAt i v) w := by
    induction w generalizing u with
    | nil => simp [mul,tailAt,lastAt]; ring
    | cons j w ih =>
      simp only [List.cons_append, mul]
      rw [ih]
      simp only [lastAt, List.cons_append, tailAt]
      ring
  funext w
  induction w generalizing g with
  | nil => simp [reflected, mul_comm]
  | cons i w ih =>
    change (f ⋆ᵣ g) (i::w).reverse = _
    rw [List.reverse_cons, main, mul, ← show reflected (lastAt i g) =
      tailAt i (reflected g) from by funext v; simp [reflected,lastAt,tailAt], ← ih]
    simp [reflected]

end
end Theory.KitaevCut.Renewal.Tree
