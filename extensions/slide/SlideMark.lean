import SlideReflect

/-!
# The bit immediately before the insertion
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def mark : ∀ {n}, ℕ → Vec n → Vec n :=
  @Nat.rec (fun n => ℕ → Vec n → Vec n) (fun _ _ => 0)
    (fun n f i => Nat.casesOn (motive := fun _ => Vec (n+1) → Vec (n+1)) i
      (fun _ => 0)
      (fun j x => pair (f j (kept x)) (if j = 0 then added x else f j (added x))))

@[simp] theorem mark_zero (x : Vec n) : mark 0 x = 0 := by cases n <;> rfl
@[simp] theorem keep_mark (i : ℕ) (x : Vec (n+1)) :
    kept (mark (i+1) x) = mark i (kept x) := rfl
@[simp] theorem add_mark (i : ℕ) (x : Vec (n+1)) :
    added (mark (i+1) x) = if i = 0 then added x else mark i (added x) := rfl

theorem mark_nonneg {x : Vec n} (hx : ∀ j, 0 ≤ x j) (i : ℕ) (j : Cube n) :
    0 ≤ mark i x j := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    cases i with
    | zero => exact le_rfl
    | succ i =>
      cases j with
      | inl j => exact ih (x := kept x) (fun k => hx (Sum.inl k)) i j
      | inr j =>
        change 0 ≤ added (mark (i+1) x) j
        rw [add_mark]
        split
        · exact hx (Sum.inr j)
        · exact ih (x := added x) (fun k => hx (Sum.inr k)) i j

theorem odd_add (i : ℕ) (x y : Vec n) :
    oddSlot i (x+y) = oddSlot i x + oddSlot i y := by
  induction n generalizing i with
  | zero => change oddSlot 0 (x+y) = oddSlot 0 x + oddSlot 0 y;apply halves_eq <;> simp
  | succ n ih =>
    cases i with
    | zero => apply halves_eq <;> simp
    | succ i => apply halves_eq <;> simp [ih,add_comm]

theorem odd_sub (i : ℕ) (x y : Vec n) :
    oddSlot i (x-y) = oddSlot i x - oddSlot i y := by
  exact eq_sub_of_add_eq ((odd_add i (x-y) y).symm.trans (by rw [sub_add_cancel]))

theorem odd_scale (i : ℕ) (c : ℝ) (x : Vec n) :
    oddSlot i (c • x) = c • oddSlot i x := by
  induction n generalizing i with
  | zero => change oddSlot 0 (c • x) = c • oddSlot 0 x;apply halves_eq <;> simp
  | succ n ih =>
    cases i with
    | zero => apply halves_eq <;> simp
    | succ i => apply halves_eq <;> simp [ih]

theorem odd_anti (i : ℕ) (x : Vec (n+1)) :
    T (n+2) *ᵥ oddSlot (i+1) x = -oddSlot (i+1) (T (n+1) *ᵥ x) := by
  apply halves_eq <;> simp

theorem odd_left (x : Vec n) :
    T (n+1) *ᵥ oddSlot 0 x + oddSlot 0 (T n *ᵥ x) = copyAt 0 x := by
  apply halves_eq <;> simp

end
end Theory.KitaevCut.Slide
