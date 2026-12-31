import LogRatioChain

/-!
# An explicit row formula for the square of the charge
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LogRatio
open Matrix Finset Set
open scoped Topology
noncomputable section

variable {m n i j k : ℕ} {a b r s t c p q K h z : ℝ}

def outgoing (t : ℝ) (n : ℕ) (u : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ j ∈ range n, rate t n j x * u (edge n j x)

def left (v : Cube (n+1) → ℝ) (x : Cube n) := v (Sum.inl x)
def right (v : Cube (n+1) → ℝ) (x : Cube n) := v (Sum.inr x)

theorem outgoing_left (t : ℝ) (v : Cube (n+1) → ℝ) (x : Cube n) :
    outgoing t (n+1) v (Sum.inl x) =
      outgoing t n (left v) x + t * right v (headFlip n x) := by
  unfold outgoing
  rw [sum_range_succ']
  rfl

theorem outgoing_right (t : ℝ) (v : Cube (n+1) → ℝ) (x : Cube n) :
    outgoing t (n+1) v (Sum.inr x) =
      outgoing t n (right v) x +
        (if n = 0 then 0 else 2 * right v (pair n x)) + t * left v (headFlip n x) := by
  unfold outgoing
  rw [sum_range_succ']
  change (∑ j ∈ range n, (rate t n j x + if j = 0 then 2 else 0) *
    right v (edge n j x)) + t * left v (headFlip n x) = _
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib]
  by_cases hn : n = 0
  · simp [hn]
  simp [hn, edge_zero, Nat.pos_of_ne_zero hn]

section Blocks
variable {X : Type} [Fintype X] [DecidableEq X] (A L B : Matrix X X ℝ)

theorem square_left (v : X ⊕ X → ℝ) (x : X) (t : ℝ) :
    (fromBlocks (A + (t^2) • 1) ((-(2*t)) • L) ((-(2*t)) • L)
      (A + (4:ℝ) • ((1+t) • (1 : Matrix X X ℝ) - B) + (t^2) • 1) *ᵥ v) (Sum.inl x) =
      (A *ᵥ (v ∘ Sum.inl)) x + t^2 * v (Sum.inl x) - 2*t * (L *ᵥ (v ∘ Sum.inr)) x := by
  simp [fromBlocks_mulVec,add_mulVec,neg_mulVec,smul_mulVec,sub_eq_add_neg]

theorem square_right (v : X ⊕ X → ℝ) (x : X) (t : ℝ) :
    (fromBlocks (A + (t^2) • 1) ((-(2*t)) • L) ((-(2*t)) • L)
      (A + (4:ℝ) • ((1+t) • (1 : Matrix X X ℝ) - B) + (t^2) • 1) *ᵥ v) (Sum.inr x) =
      (A *ᵥ (v ∘ Sum.inr)) x + t^2 * v (Sum.inr x) - 2*t * (L *ᵥ (v ∘ Sum.inl)) x +
      4*((1+t)*v (Sum.inr x) - (B *ᵥ (v ∘ Sum.inr)) x) := by
  simp [fromBlocks_mulVec,add_mulVec,neg_mulVec,smul_mulVec,sub_mulVec]
  ring

end Blocks

theorem square_row (ht : 0 < t) (n : ℕ) (u : Cube n → ℝ) (x : Cube n) :
    ((D t n * D t n) *ᵥ u) x = 2*(price t n x * u x - outgoing t n u x) := by
  induction n with
  | zero =>
    rw [← mulVec_mulVec,D,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec]
    rw [show price t 0 x = (t-1)^2/2 by rfl]
    simp [outgoing]
    ring
  | succ n ih =>
    have aux := P_sq (site ht n) 1
    rw [one_mul] at aux
    refine (congrArg (fun M => (M *ᵥ (u : Cube n ⊕ Cube n → ℝ)) x) aux).trans ?_
    rcases x with x|x
    · refine (square_left (D t n * D t n) (T n) (J n) u x t).trans ?_
      change ((D t n * D t n) *ᵥ left u) x + t^2 * left u x -
          2*t * (T n *ᵥ right u) x =
        2*((price t n x + t^2/2)*left u x - outgoing t (n+1) u (Sum.inl x))
      rw [ih,act_T,outgoing_left]
      ring
    · refine (square_right (D t n * D t n) (T n) (J n) u x t).trans ?_
      change ((D t n * D t n) *ᵥ right u) x + t^2 * right u x -
          2*t * (T n *ᵥ left u) x + 4*((1+t)*right u x - (J n *ᵥ right u) x) =
        2*((price t n x + t^2/2 + 2*(1+t) - (if n = 0 then 2 else 0))*right u x -
          outgoing t (n+1) u (Sum.inr x))
      rw [ih,act_T,act_J,outgoing_right]
      by_cases hn : n = 0
      · subst n; simp [pair]; ring
      · simp only [ite_eq_right hn]; ring

end
end Theory.KitaevCut.LogRatio
