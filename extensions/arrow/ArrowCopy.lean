import ArrowRaise

/-!
# Splitting the marked step into two orientations
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Arrow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

/-- Sum of the n deterministic moves sending a set bit to the next site
by flipping both. The bit disappears at the last site. -/
noncomputable def forward : (n : ℕ) → Mat n :=
  Nat.rec (motive := fun n => Mat n) 0
    (fun n C => (fromBlocks (1+C) 0 (T n) C : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ))

theorem forward_zero : forward 0 = 0 := rfl
theorem forward_succ (n : ℕ) :
    forward (n+1) = (fromBlocks (1+forward n) 0 (T n) (forward n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := rfl

theorem forward_nonneg (n : ℕ) : ∀ i j, 0 ≤ forward n i j := by
  induction n with
  | zero => simp [forward_zero]
  | succ n ih =>
    rw [forward_succ]
    rintro (i|i) (j|j)
    · simp only [fromBlocks_apply₁₁,Matrix.add_apply,Matrix.one_apply]
      exact add_nonneg (by split <;> norm_num) (ih _ _)
    · simp
    · simp [← first_eq]
    · exact ih _ _

theorem paint_split (n : ℕ) :
    realOf (marked n) = (2:ℝ) • (forward n + (forward n)ᵀ) := by
  suffices h : ∀ i j, realOf (marked n) i j = 2 * (forward n i j + forward n j i) by
    ext i j
    exact h i j
  induction n with
  | zero => simp [forward_zero,realOf,marked]
  | succ n ih =>
    have hm (i j : Cube n) : (marked n i j : ℝ) = 2 * (forward n i j + forward n j i) :=
      ih i j
    have hs (i j : Cube n) : T n j i = T n i j :=
      congrFun (congrFun (site zero_lt_one n).tsym i) j
    rw [forward_succ]
    rintro (i|i) (j|j) <;>
      simp only [realOf,marked,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
        fromBlocks_apply₂₂,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.zero_apply]
        <;> simp [hm,first_eq,hs,eq_comm]
    split
    all_goals ring

theorem remove_flip (n : ℕ) :
    remove n * T n + T n * remove n = 1 - T n := by
  cases n with
  | zero => simp [remove_zero,T]
  | succ n =>
    have hb (U : Mat n) :
        let V := (fromBlocks U 0 1 (-1-U) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
        let X := (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
        V * X + X * V = 1-X := by
      dsimp only
      rw [fromBlocks_multiply,fromBlocks_multiply]
      ext (i|i) (j|j) <;> simp [Matrix.one_apply]
    exact hb (remove n)

theorem slide_forward (n : ℕ) :
    remove n * forward n = forward n * remove n := by
  induction n with
  | zero => simp [forward_zero]
  | succ n ih =>
    have hb (U C X : Mat n) (hU : U * C = C * U) (hX : U * X + X * U = 1-X) :
        let V := (fromBlocks U 0 1 (-1-U) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
        let F := (fromBlocks (1+C) 0 X C : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
        V * F = F * V := by
      dsimp only
      rw [fromBlocks_multiply,fromBlocks_multiply]
      simp only [zero_mul,mul_zero,zero_add,add_zero,mul_add,add_mul,one_mul,mul_one,
        sub_mul,mul_sub,neg_mul,mul_neg,hU,neg_zero,sub_zero]
      congr 1
      rw [show X * U = 1-X-U*X by rw [← hX];abel]
      abel
    exact hb _ _ _ ih (remove_flip n)

end
end Theory.KitaevCut.Arrow
