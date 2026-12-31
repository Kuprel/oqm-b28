import TurnTest

/-!
# Two integer matrices on the cut cube
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

abbrev Vec (n : ℕ) := Cube n → ℝ
abbrev Count (n : ℕ) := Matrix (Cube n) (Cube n) ℕ

def first : ∀ n, Count n
  | 0 => 1
  | n+1 => (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℕ)

def both : ∀ n, Count n
  | 0 => 1
  | n+1 => (fromBlocks 0 (first n) (first n) 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℕ)

noncomputable def ordinary : ∀ n, Count n
  | 0 => 0
  | n+1 => (fromBlocks (ordinary n + (4:ℕ) • 1) 0 0 (ordinary n + (4:ℕ) • both n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℕ)

noncomputable def marked : ∀ n, Count n
  | 0 => 0
  | n+1 => (fromBlocks (marked n + (4:ℕ) • 1) ((2:ℕ) • first n) ((2:ℕ) • first n)
      (marked n) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℕ)

def realOf (M : Count n) : Mat n := fun x y => M x y

def layer (n : ℕ) (t : ℝ) := realOf (ordinary n) + t • realOf (marked n)
def walk (n : ℕ) (t : ℝ) := 1 + layer n t

def level (n : ℕ) (t : ℝ) := 1 + 4*(n:ℝ) + (4*n-2)*t + (n+1:ℝ)*t^2

theorem layer_apply (x y : Cube n) (t : ℝ) :
    layer n t x y = (ordinary n x y : ℝ) + t * marked n x y := rfl

theorem layer_nonneg (ht : 0 ≤ t) (i j : Cube n) : 0 ≤ layer n t i j := by
  rw [layer_apply]
  positivity

theorem first_eq (x y : Cube n) : (first n x y : ℝ) = T n x y := by
  cases n with
  | zero => simp [first,T,Matrix.one_apply,apply_ite (Nat.cast : ℕ → ℝ)]
  | succ n =>
    cases x <;> cases y <;> simp [first,T,Matrix.one_apply,apply_ite (Nat.cast : ℕ → ℝ)]

theorem both_eq (x y : Cube n) : (both n x y : ℝ) = J n x y := by
  cases n with
  | zero => simp [both,J,Matrix.one_apply,apply_ite (Nat.cast : ℕ → ℝ)]
  | succ n => cases x <;> cases y <;> simp [both,J,first_eq]

end
end Theory.KitaevCut.PinRow
