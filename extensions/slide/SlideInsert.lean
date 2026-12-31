import WalshTest

/-!
# Insertion of a zero, a one or a signed one at a chosen position
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def slot (b : Bool) : ∀ {n}, ℕ → Vec n → Vec (n+1) :=
  @Nat.rec (fun n => ℕ → Vec n → Vec (n+1))
    (fun _ x => if b then pair 0 x else pair x 0)
    (fun n f i => Nat.casesOn (motive := fun _ => Vec (n+1) → Vec (n+2)) i
      (fun x => if b then pair 0 x else pair x 0)
      (fun j x => pair (f j (kept x)) (f j (added x))))

@[simp] theorem left_0 (x : Vec n) : slot false 0 x = pair x 0 := by cases n <;> rfl
@[simp] theorem left_1 (x : Vec n) : slot true 0 x = pair 0 x := by cases n <;> rfl

@[simp] theorem keep_slot (b : Bool) (i : ℕ) (x : Vec (n+1)) :
    kept (slot b (i+1) x) = slot b i (kept x) := rfl
@[simp] theorem add_slot (b : Bool) (i : ℕ) (x : Vec (n+1)) :
    added (slot b (i+1) x) = slot b i (added x) := rfl

def oddSlot : ∀ {n}, ℕ → Vec n → Vec (n+1) :=
  @Nat.rec (fun n => ℕ → Vec n → Vec (n+1)) (fun _ x => pair 0 x)
    (fun n f i => Nat.casesOn (motive := fun _ => Vec (n+1) → Vec (n+2)) i
      (fun x => pair 0 x)
      (fun j x => pair (f j (kept x)) (-f j (added x))))

@[simp] theorem odd_zero (x : Vec n) : oddSlot 0 x = pair 0 x := by cases n <;> rfl
@[simp] theorem keep_odd (i : ℕ) (x : Vec (n+1)) :
    kept (oddSlot (i+1) x) = oddSlot i (kept x) := rfl
@[simp] theorem add_odd (i : ℕ) (x : Vec (n+1)) :
    added (oddSlot (i+1) x) = -oddSlot i (added x) := rfl

@[simp] theorem keep_nil : kept (0 : Vec (n+1)) = 0 := rfl
@[simp] theorem add_nil : added (0 : Vec (n+1)) = 0 := rfl

theorem slot_zero (b : Bool) (i : ℕ) : slot b i (0 : Vec n) = 0 := by
  induction n generalizing i with
  | zero => cases b <;> apply halves_eq <;> rfl
  | succ n ih =>
    cases i with
    | zero => cases b <;> apply halves_eq <;> rfl
    | succ i => apply halves_eq <;> simp [ih]

theorem slot_add (b : Bool) (i : ℕ) (x y : Vec n) :
    slot b i (x+y) = slot b i x + slot b i y := by
  induction n generalizing i with
  | zero =>
    change slot b 0 (x+y) = slot b 0 x + slot b 0 y
    cases b <;> apply halves_eq <;> simp
  | succ n ih =>
    cases i with
    | zero => cases b <;> apply halves_eq <;> simp
    | succ i => apply halves_eq <;> simp [ih]

theorem slot_scale (b : Bool) (i : ℕ) (a : ℝ) (x : Vec n) :
    slot b i (a • x) = a • slot b i x := by
  induction n generalizing i with
  | zero =>
    change slot b 0 (a • x) = a • slot b 0 x
    cases b <;> apply halves_eq <;> simp
  | succ n ih =>
    cases i with
    | zero => cases b <;> apply halves_eq <;> simp
    | succ i => apply halves_eq <;> simp [ih]

end
end Theory.KitaevCut.Slide
