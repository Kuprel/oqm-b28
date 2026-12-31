import PinRowTail

/-!
# Nonnegative integer counts of paths by the number of marks
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

abbrev Col (n : ℕ) := Cube n → ℕ

def natural (n : ℕ) : Count n := 1 + ordinary n

noncomputable def column (n : ℕ) : ℕ → ℕ → Col n
  | 0, 0 => Pi.single (vac n) 1
  | 0, _+1 => 0
  | k+1, 0 => natural n *ᵥ column n k 0
  | k+1, j+1 => natural n *ᵥ column n k (j+1) + marked n *ᵥ column n k j

def singles : ∀ {n}, Col n → ℕ :=
  @Nat.rec (fun n => Col n → ℕ) (fun _ => 0)
    (fun n f x => f (x ∘ Sum.inl) + x (Sum.inr (vac n)))

def home (n k j : ℕ) := column n k j (vac n)
def away (n k j : ℕ) := singles (column n k j)

theorem column_high (h : k < j) : column n k j = 0 := by
  induction k generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [column,ih (by omega : k < j+1),ih (by omega : k < j),mulVec_zero,mulVec_zero,add_zero]

theorem home_pos (n k : ℕ) : 0 < home n k 0 := by
  induction k with
  | zero => simp [home,column]
  | succ k ih =>
    rw [home,column,natural,add_mulVec,one_mulVec,Pi.add_apply]
    exact ih.trans_le (Nat.le_add_right _ _)

def readCol (x : Col n) : Vec n := fun i => (x i : ℝ)

theorem read_single (x : Col n) : singleSum (readCol x) = (singles x : ℝ) := by
  induction n with
  | zero => exact Nat.cast_zero.symm
  | succ n ih =>
    change singleSum (readCol (x ∘ Sum.inl)) + (x (Sum.inr (vac n)) : ℝ) =
      ((singles (x ∘ Sum.inl) + x (Sum.inr (vac n)) : ℕ) : ℝ)
    rw [ih,Nat.cast_add]

theorem read_add (x y : Col n) : readCol (x+y) = readCol x + readCol y := by
  funext i
  simp [readCol]

theorem read_apply (M : Count n) (x : Col n) :
    readCol (M *ᵥ x) = realOf M *ᵥ readCol x := by
  funext i
  simp [mulVec,dotProduct,readCol,realOf]

theorem real_natural (n : ℕ) : realOf (natural n) = 1 + realOf (ordinary n) := by
  ext i j
  simp [natural,realOf,Matrix.one_apply,apply_ite (Nat.cast : ℕ → ℝ)]

theorem split_walk (n : ℕ) (t : ℝ) : walk n t = realOf (natural n) + t • realOf (marked n) := by
  rw [walk,layer,real_natural,add_assoc]

theorem column_start (n : ℕ) : readCol (column n 0 0) = empty n := by
  funext i
  by_cases e : i = vac n
  · subst i;simp [readCol,column,empty]
  · simp [readCol,column,empty,Pi.single_eq_of_ne e]

end
end Theory.KitaevCut.PinRow
