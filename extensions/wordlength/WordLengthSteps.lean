import WordLengthFourier

/-! Local terms in each of the two integer matrices. -/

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

def swapPair (i : ℕ) (x : V n) : V n := X (i+1) (X i x)
def gate (i : ℕ) (x : V n) : V n :=
  fun z => if spin n i z = 1 then x z else swapPair (i+1) x z
def bonus (i : ℕ) (x : V n) : V n :=
  fun z => (1 + spin n i z) * x z + swapPair i x z

theorem pair_apply (i : ℕ) (x : V n) (z : Cube n) :
    swapPair i x z = x (two n i z) := rfl

theorem gate_eq (i : ℕ) (x : V n) :
    gate i x = (1/2:ℝ) • (x + Z i x + (swapPair (i+1) x - Z i (swapPair (i+1) x))) := by
  funext z
  rcases spin_pm i z with h|h <;> norm_num [gate,Z,h] <;> ring

theorem bonus_eq (i : ℕ) (x : V n) : bonus i x = x + Z i x + swapPair i x := by
  ext z
  simp [bonus,Z,add_mul]

theorem T_act (x : V n) : T n *ᵥ x = X 0 x := by
  cases n with
  | zero => rw [T,one_mulVec];rfl
  | succ n =>
    apply by_parts
    · rw [Tlo,X_left]
    · rw [Thi,X_right]

theorem J_act (x : V n) : J n *ᵥ x = swapPair 0 x := by
  cases n with
  | zero => rw [J,one_mulVec];rfl
  | succ n =>
    change Cube n ⊕ Cube n → ℝ at x
    rw [J]
    erw [fromBlocks_mulVec,zero_mulVec,zero_add,zero_mulVec,add_zero]
    rw [T_act,T_act]
    apply by_parts <;> rfl

theorem idle_lo (x : V (n+1)) :
    lo (idle (n+1) *ᵥ x) = idle n *ᵥ lo x + (4:ℝ) • lo x := by
  change Cube n ⊕ Cube n → ℝ at x
  erw [idle,fromBlocks_mulVec,zero_mulVec,add_zero,add_mulVec,smul_mulVec,one_mulVec]
  rfl

theorem idle_hi (x : V (n+1)) :
    hi (idle (n+1) *ᵥ x) = idle n *ᵥ hi x + (4:ℝ) • swapPair 0 (hi x) := by
  change Cube n ⊕ Cube n → ℝ at x
  erw [idle,fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add]
  exact show (idle n + (4:ℝ) • J n) *ᵥ hi x = _ from by
    rw [add_mulVec,smul_mulVec,J_act]

theorem move_lo (x : V (n+1)) :
    lo (move (n+1) *ᵥ x) = move n *ᵥ lo x + (2:ℝ) • lo x + X 0 (hi x) := by
  change Cube n ⊕ Cube n → ℝ at x
  erw [move,fromBlocks_mulVec,add_mulVec,smul_mulVec,one_mulVec]
  rw [T_act]
  rfl

theorem move_hi (x : V (n+1)) :
    hi (move (n+1) *ᵥ x) = X 0 (lo x) + move n *ᵥ hi x := by
  change Cube n ⊕ Cube n → ℝ at x
  erw [move,fromBlocks_mulVec]
  rw [T_act,T_act]
  rfl

end
end Theory.KitaevCut.WordLength
