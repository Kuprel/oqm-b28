import WordLengthSteps

/-! Splitting one move into its choices of bit. -/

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

theorem gate_low (i : ℕ) (v : V (n+1)) : lo (gate (i+1) v) = gate i (lo v) := rfl
theorem gate_high (i : ℕ) (v : V (n+1)) : hi (gate (i+1) v) = gate i (hi v) := rfl
theorem bonus_low (i : ℕ) (v : V (n+1)) : lo (bonus (i+1) v) = bonus i (lo v) := rfl
theorem bonus_high (i : ℕ) (v : V (n+1)) : hi (bonus (i+1) v) = bonus i (hi v) := rfl

theorem idle_sum (x : V n) :
    idle n *ᵥ x = x + (4:ℝ) • ∑ i ∈ Finset.range n, gate i x := by
  induction n with
  | zero => simp [idle]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    rcases z with z|z
    · change lo (idle (n+1) *ᵥ x) z = _
      rw [idle_lo,ih]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
      have h (i : ℕ) : gate (i+1) x (.inl z) = gate i (lo x) z := rfl
      have e : gate 0 x (.inl z) = lo x z := by simp [gate,spin,lo];rfl
      rw [e]
      simp only [h]
      rw [show x (.inl z) = lo x z by rfl]
      ring
    · change hi (idle (n+1) *ᵥ x) z = _
      rw [idle_hi,ih]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
      have h (i : ℕ) : gate (i+1) x (.inr z) = gate i (hi x) z := rfl
      have e : gate 0 x (.inr z) = swapPair 0 (hi x) z := by
        change (if (-1:ℝ) = 1 then hi x z else swapPair 0 (hi x) z) = _
        norm_num
      rw [e]
      simp only [h]
      rw [show x (.inr z) = hi x z by rfl]
      ring

theorem move_sum (x : V n) : move n *ᵥ x = ∑ i ∈ Finset.range n, bonus i x := by
  induction n with
  | zero => simp [move]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    funext z
    simp only [Pi.add_apply,Finset.sum_apply]
    rcases z with z|z
    · change lo (move (n+1) *ᵥ x) z = _
      rw [move_lo,ih]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
      have h (i : ℕ) : bonus (i+1) x (.inl z) = bonus i (lo x) z := rfl
      have e : bonus 0 x (.inl z) = (1+1) * lo x z + X 0 (hi x) z := rfl
      rw [e]
      simp only [h]
      ring
    · change hi (move (n+1) *ᵥ x) z = _
      rw [move_hi,ih]
      simp only [Pi.add_apply,Finset.sum_apply]
      have h (i : ℕ) : bonus (i+1) x (.inr z) = bonus i (hi x) z := rfl
      have e : bonus 0 x (.inr z) = (1 + -1) * hi x z + X 0 (lo x) z := rfl
      rw [e]
      simp only [h]
      ring

end
end Theory.KitaevCut.WordLength
