import LogRatioGood
import TurnBounds

/-!
# Individual signed flips in the parameter direction
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.FarSign
open Matrix Finset Set Filter KitaevLimit LogRatio Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def flip : ∀ n, ℕ → Cube n → Cube n :=
  Nat.rec (motive := fun n => ℕ → Cube n → Cube n)
    (fun _ => id)
    (fun n f i => Nat.casesOn (motive := fun _ => Cube (n+1) → Cube (n+1)) i
      Sum.swap (fun j => Sum.map (f j) (f j)))

def sign : ∀ n, ℕ → Cube n → ℝ :=
  Nat.rec (motive := fun n => ℕ → Cube n → ℝ)
    (fun _ _ => 1)
    (fun n f i => Nat.casesOn (motive := fun _ => Cube (n+1) → ℝ) i
      (fun _ => 1) (fun j => Sum.elim (f j) (fun x => -f j x)))

theorem flip_first (n : ℕ) (x : Cube n) : flip n 0 x = headFlip n x := by
  cases n <;> rfl

theorem sign_abs (n i : ℕ) (x : Cube n) : |sign n i x| = 1 := by
  induction n generalizing i with
  | zero => exact abs_one
  | succ n ih =>
    cases i with
    | zero => exact abs_one
    | succ i =>
      rcases x with x|x
      · exact ih i x
      · exact (abs_neg (sign n i x)).trans (ih i x)

def act (n i : ℕ) (u : Cube n → ℝ) (x : Cube n) : ℝ :=
  sign n i x * u (flip n i x)

theorem direction_halves {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u : ι ⊕ ι → ℝ) :
    fromBlocks A 1 1 (-A) *ᵥ u =
      Sum.elim (A *ᵥ (u ∘ Sum.inl) + (u ∘ Sum.inr))
        ((u ∘ Sum.inl) + -(A *ᵥ (u ∘ Sum.inr))) := by
  simp [fromBlocks_mulVec,neg_mulVec]

theorem direction_apply (n : ℕ) (u : Cube n → ℝ) (x : Cube n) :
    (direction n *ᵥ u) x = ∑ i ∈ range (n+1), act n i u x := by
  induction n with
  | zero =>
    rw [direction_zero,one_mulVec,sum_range_one]
    exact (one_mul (u x)).symm
  | succ n ih =>
    rw [direction_succ, sum_range_succ']
    refine (congrFun (direction_halves (direction n) u) x).trans ?_
    rcases x with x|x
    · change (direction n *ᵥ kept u) x + added u x =
        (∑ i ∈ range (n+1), act n i (kept u) x) + 1 * added u x
      rw [ih, one_mul]
    · change kept u x + -(direction n *ᵥ added u) x =
        (∑ i ∈ range (n+1), -sign n i x * added u (flip n i x)) + 1 * kept u x
      simp only [ih, act, neg_mul, sum_neg_distrib, one_mul, add_comm]

def summand (i : ℕ) (u : Cube n → ℝ) (v : Cube (n+1) → ℝ) :=
  act n i (kept v) ⬝ᵥ u

theorem decomposition (u : Cube n → ℝ) (v : Cube (n+1) → ℝ) :
    (direction n *ᵥ u) ⬝ᵥ kept v = ∑ i ∈ range (n+1), summand i u v := by
  rw [← symm_dot (direction_symm n),dotProduct_comm]
  unfold summand dotProduct
  simp only [direction_apply, sum_mul]
  exact sum_comm

end
end Theory.KitaevCut.FarSign
