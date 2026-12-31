import LogRatioEstimate

/-!
# Commuting pair flips on the cut chain
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LogRatio
open Matrix Finset Set
open scoped Topology
noncomputable section

variable {m n i j k : ℕ} {a b r s t c p q K h z : ℝ}

def headFlip : ∀ n, Cube n → Cube n
  | 0 => id
  | _+1 => Sum.swap

def pair : ∀ n, Cube n → Cube n
  | 0 => id
  | n+1 => Sum.elim (fun z => Sum.inr (headFlip n z)) (fun z => Sum.inl (headFlip n z))

def edge : ∀ n, ℕ → Cube n → Cube n :=
  Nat.rec (motive := fun n => ℕ → Cube n → Cube n) (fun _ => id)
    (fun n e i => Nat.casesOn (motive := fun _ => Cube (n+1) → Cube (n+1)) i
      (pair (n+1)) (fun k => Sum.map (e k) (e k)))

theorem edge_succ (n i : ℕ) : edge (n+1) (i+1) = Sum.map (edge n i) (edge n i) := rfl

theorem head_twice (n : ℕ) (x : Cube n) : headFlip n (headFlip n x) = x := by
  cases n with
  | zero => rfl
  | succ n => rcases x with x|x <;> rfl

theorem pair_twice (n : ℕ) (x : Cube n) : pair n (pair n x) = x := by
  cases n with
  | zero => rfl
  | succ n =>
    rcases x with x|x
    · exact congrArg (@Sum.inl (Cube n) (Cube n)) (head_twice n x)
    · exact congrArg (@Sum.inr (Cube n) (Cube n)) (head_twice n x)

theorem head_edge (n i : ℕ) (x : Cube n) :
    headFlip n (edge n i x) = edge n i (headFlip n x) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases i <;> rcases x with x|x <;> rfl

theorem pair_edge (n i : ℕ) (x : Cube n) :
    pair n (edge n i x) = edge n i (pair n x) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases i with
    | zero => rfl
    | succ i =>
      rcases x with x|x
      · exact congrArg (@Sum.inr (Cube n) (Cube n)) (head_edge n i x)
      · exact congrArg (@Sum.inl (Cube n) (Cube n)) (head_edge n i x)

theorem edge_twice (n i : ℕ) (x : Cube n) : edge n i (edge n i x) = x := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => exact pair_twice (n+1) x
    | succ i => rcases x with x|x <;> simp [edge_succ,ih] <;> rfl

theorem edge_comm (n i j : ℕ) (x : Cube n) :
    edge n i (edge n j x) = edge n j (edge n i x) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => exact pair_edge (n+1) j x
    | succ i =>
      cases j with
      | zero => exact (pair_edge (n+1) (i+1) x).symm
      | succ j => rcases x with x|x <;> simp [edge_succ,ih i j] <;> rfl

theorem blocks_flip {X : Type} [Fintype X] (A : Matrix X X ℝ) (w : X ⊕ X → ℝ) :
    (fromBlocks 0 A A 0 *ᵥ w) = Sum.elim (A *ᵥ (w ∘ Sum.inr)) (A *ᵥ (w ∘ Sum.inl)) := by
  rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add,add_zero]

theorem act_T (n : ℕ) (u : Cube n → ℝ) (x : Cube n) :
    (T n *ᵥ u) x = u (headFlip n x) := by
  cases n with
  | zero => rw [T,one_mulVec]; rfl
  | succ n =>
    have h := blocks_flip (1 : Matrix (Cube n) (Cube n) ℝ) u
    rw [one_mulVec,one_mulVec] at h
    rcases x with x|x <;> exact congrFun h _

theorem act_J (n : ℕ) (u : Cube n → ℝ) (x : Cube n) :
    (J n *ᵥ u) x = u (pair n x) := by
  cases n with
  | zero => rw [J,one_mulVec]; rfl
  | succ n =>
    have h := blocks_flip (T n) u
    rcases x with x|x
    · exact (congrFun h (Sum.inl x)).trans (act_T n (u ∘ Sum.inr) x)
    · exact (congrFun h (Sum.inr x)).trans (act_T n (u ∘ Sum.inl) x)

theorem edge_zero (n : ℕ) (x : Cube n) : edge n 0 x = pair n x := by
  cases n <;> rfl

end
end Theory.KitaevCut.LogRatio
