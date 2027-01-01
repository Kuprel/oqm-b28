import WordLengthBudget

/-! A bound relative to the unsigned product for each of the two letters. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordLength
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

open PowerWords
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

theorem pair_sym (n : ℕ) : (J n)ᵀ = J n := by
  cases n with
  | zero => simp [J]
  | succ n =>
    erw [J,fromBlocks_transpose]
    simp only [transpose_zero,(site zero_lt_one n).tsym]
    rfl

theorem idle_sym (n : ℕ) : (idle n)ᵀ = idle n := by
  induction n with
  | zero => simp [idle]
  | succ n ih =>
    erw [idle,fromBlocks_transpose]
    simp only [transpose_add,transpose_smul,transpose_zero,transpose_one,ih,
      pair_sym]
    rfl

theorem move_sym (n : ℕ) : (move n)ᵀ = move n := by
  induction n with
  | zero => simp [move]
  | succ n ih =>
    erw [move,fromBlocks_transpose]
    simp only [transpose_add,transpose_smul,transpose_one,ih,(site zero_lt_one n).tsym]
    rfl

def price (b : Bool) : ℕ := if b then 2 else 4

def letter (n : ℕ) (b : Bool) := op (idle n) (move n) b

theorem letter_sym (n : ℕ) (b : Bool) : (letter n b)ᵀ = letter n b := by
  cases b
  · exact idle_sym n
  · exact move_sym n

theorem letter_dot (b : Bool) (x y : V n) :
    (letter n b *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (letter n b *ᵥ y) :=
  (symm_dot (letter_sym n b) x y).symm

theorem Cover.letter (h : Cover u v) (b : Bool) :
    Cover (WordLength.letter n b *ᵥ u) (WordLength.letter n b *ᵥ v) := by
  cases b
  · exact h.idle
  · exact h.move

theorem P0.letter (h : P0 u) (b : Bool) :
    P0 (WordLength.letter n b *ᵥ u) := by
  cases b
  · exact h.idle
  · exact h.move

theorem Both.letter (h : Both u) (b : Bool) :
    Both (WordLength.letter n b *ᵥ u) := ⟨h.1.letter b,h.2.letter b⟩

theorem bound_letter {M : Action n} (h : Ready M) (hu : Both u) (hv : Both v)
    (hw : P0 w) (hc : Cover v w) (b : Bool) :
    (n:ℝ) * ((M u ⬝ᵥ (letter n b *ᵥ w)) - (M (letter n b *ᵥ u) ⬝ᵥ w)) ≤
      price b * ((letter n b *ᵥ u) ⬝ᵥ v) := by
  rw [← letter_dot,← sub_dotProduct]
  cases b with
  | false =>
    change (n:ℝ) * ((idle n *ᵥ M u - M (idle n *ᵥ u)) ⬝ᵥ w) ≤
      ((4:ℕ):ℝ) * ((idle n *ᵥ u) ⬝ᵥ v)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (idle_budget h hu hv hw hc)
      (Nat.cast_nonneg (α := ℝ) n),idle_lower hu hv,hu.1.dot hv.1]
  | true =>
    change (n:ℝ) * ((move n *ᵥ M u - M (move n *ᵥ u)) ⬝ᵥ w) ≤
      ((2:ℕ):ℝ) * ((move n *ᵥ u) ⬝ᵥ v)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (move_budget h hu hv hw hc)
      (Nat.cast_nonneg (α := ℝ) n),move_lower hu hv]

end
end Theory.KitaevCut.WordLength
