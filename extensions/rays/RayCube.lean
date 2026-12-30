import ProductClosure

/-!
# Evaluating finite cube tests by splitting the first bit
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

def every (n : ℕ) : (Cube n → Bool) → Bool :=
  Nat.rec (motive := fun i => (Cube i → Bool) → Bool)
    (fun f => f ()) (fun _ all f =>
      all (fun i => f (Sum.inl i)) && all (fun i => f (Sum.inr i))) n

def total (n : ℕ) : Vec n → ℤ :=
  Nat.rec (motive := fun i => Vec i → ℤ)
    (fun f => f ()) (fun _ sum f =>
      sum (fun i => f (Sum.inl i)) + sum (fun i => f (Sum.inr i))) n

theorem every_true (f : Cube n → Bool) :
    every n f = true ↔ ∀ i, f i = true := by
  induction n with
  | zero =>
    change f () = true ↔ ∀ i : Unit, f i = true
    exact ⟨fun h i => by cases i; exact h, fun h => h ()⟩
  | succ n ih =>
    change (every n (fun i => f (Sum.inl i)) && every n (fun i => f (Sum.inr i))) = true ↔ _
    rw [Bool.and_eq_true,ih,ih]
    exact ⟨fun h i => by cases i with
      | inl j => exact h.1 j
      | inr j => exact h.2 j,fun h => ⟨fun i => h _,fun i => h _⟩⟩

theorem total_eq (f : Vec n) : total n f = ∑ i, f i := by
  induction n with
  | zero =>
    change f () = ∑ i : Unit, f i
    exact (Fintype.sum_unique (M := ℤ) (ι := Unit) (fun i => f i)).symm
  | succ n ih =>
    change total n (fun i => f (Sum.inl i)) + total n (fun i => f (Sum.inr i)) =
      ∑ i : Cube n ⊕ Cube n, f i
    rw [ih,ih]
    exact (Fintype.sum_sum_type (fun i : Cube n ⊕ Cube n => f i)).symm

def inner (x y : Vec n) : ℤ := total n (fun i => x i * y i)

def action (M : IMat n) (x : Vec n) : Vec n := fun i => inner (M i) x

theorem inner_eq (x y : Vec n) : inner x y = x ⬝ᵥ y := total_eq _

theorem action_eq (M : IMat n) (x : Vec n) : action M x = M *ᵥ x :=
  funext fun i => inner_eq (M i) x

def equal (v w : Vec n) : Bool :=
  every n (fun j => v j == w j)

theorem equal_true (v w : Vec n) : equal v w = true ↔ v = w := by
  rw [equal,every_true]
  simp [funext_iff]

def allRows (f : Fin m → Bool) : Bool := (List.finRange m).all f

theorem all_true (f : Fin m → Bool) : allRows f = true ↔ ∀ i, f i = true := by
  rw [allRows,List.all_eq_true]
  simp

end
end Theory.KitaevCut.Products.Rays
