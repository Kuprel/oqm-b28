import CutBitsFlip
import PackedCutZero

/-!
# Signed action as a sum of bit permutations
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

variable (v : Cube n → ℤ)

def term (j k : ℕ) (x : Cube n) : ℤ := sign n j x * v (flip n k x)

def mix (p L : ℤ) (v : Cube n → ℤ) (x : Cube n) : ℤ :=
  p * inc n v x + L * act 0 n v x

theorem cast_mix (p L : ℤ) (x : Cube n) :
    (mix p L v x : ℝ) = scaled p L (vec v) x := by
  simp only [mix,Int.cast_add,Int.cast_mul,cast_inc,cast_act,Int.cast_zero,
    scaled,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem termL (w : Cube (n+1) → ℤ) (j k : ℕ) (x : Cube n) :
    term w (j+1) (k+1) (Sum.inl x) = term (n := n) (w ∘ Sum.inl) j k x := by
  unfold term
  erw [signL,flipL]
  rfl

theorem termR (w : Cube (n+1) → ℤ) (j k : ℕ) (x : Cube n) :
    term w (j+1) (k+1) (Sum.inr x) = -term (n := n) (w ∘ Sum.inr) j k x := by
  unfold term
  erw [signR,flipR,neg_mul]
  rfl

theorem flipH (x : Cube n) : flip n 0 x = flipHead n x := by
  cases n with
  | zero => cases x;rfl
  | succ n => rfl

def row (p L : ℤ) (v : Cube n → ℤ) (j : ℕ) (x : Cube n) : ℤ :=
  p * term v j j x + L * (term v (j+1) (j+1) x - term v j (j+1) x)

theorem rowL (w : Cube (n+1) → ℤ) (j : ℕ) (x : Cube n) :
    row p L w (j+1) (Sum.inl x) = row (n := n) p L (w ∘ Sum.inl) j x := by
  unfold row; erw [termL,termL,termL]

theorem rowR (w : Cube (n+1) → ℤ) (j : ℕ) (x : Cube n) :
    row p L w (j+1) (Sum.inr x) = -row (n := n) p L (w ∘ Sum.inr) j x := by
  unfold row; erw [termR,termR,termR];ring

theorem rowL0 (w : Cube (n+1) → ℤ) (x : Cube n) :
    row p L w 0 (Sum.inl x) = p * w (Sum.inr x) := by
  change p * (1 * w (Sum.inr x)) + L * (1 * w (Sum.inl (flip n 0 x)) - 1 * w (Sum.inl (flip n 0 x))) = _
  ring

theorem rowR0 (w : Cube (n+1) → ℤ) (x : Cube n) :
    row p L w 0 (Sum.inr x) = p * w (Sum.inl x) - L * (2 * w (Sum.inr (flipHead n x))) := by
  change p * (1 * w (Sum.inl x)) + L * (-1 * w (Sum.inr (flip n 0 x)) - 1 * w (Sum.inr (flip n 0 x))) = _
  rw [flipH];ring

theorem mix_sum (p L : ℤ) (x : Cube n) :
    mix p L v x = (∑ j ∈ range n, row p L v j x) + (p-L) * term v n n x := by
  induction n with
  | zero =>
    change Unit → ℤ at v
    change Unit at x
    cases x
    simp [mix,inc,act,term,flip,sign,par];ring
  | succ n ih =>
    rw [sum_range_succ']
    cases x with
    | inl x =>
      simp only [rowL,rowL0,termL]
      have e := ih (v ∘ Sum.inl) x
      simp only [mix,inc,act,Sum.elim_inl] at e ⊢
      linear_combination e
    | inr x =>
      simp only [rowR,rowR0,termR,Finset.sum_neg_distrib]
      have e := ih (v ∘ Sum.inr) x
      simp only [mix,inc,act,Sum.elim_inr] at e ⊢
      linear_combination -e


end
end Theory.KitaevCut.CutBits
