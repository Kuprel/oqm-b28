import WordLengthMix

/-! Closure under partial sums of the individual terms. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordFraction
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

open WordLength
variable {M : Action n} {v₁ v₂ v₃ v₄ : V n}

theorem plus (h : Both u) (k : Both v) : Both (u+v) := by
  constructor
  · exact fun z => add_nonneg (h.1 z) (k.1 z)
  · apply WordLength.covered
    intro z
    rw [F,mulVec_add,Pi.add_apply]
    exact add_nonneg (freq h z) (freq k z)

theorem mult (h : Both u) (k : 0 ≤ a) : Both (a • u) := by
  constructor
  · intro z
    rw [Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg k (h.1 z)
  · apply WordLength.covered
    intro z
    rw [F,mulVec_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg k (freq h z)

theorem empty (n : ℕ) : Both (0 : V n) := by
  constructor
  · exact fun _ => le_rfl
  · apply WordLength.covered
    simp [P0,F]

theorem collect {g : ℕ → V n} (s : Finset ℕ) (h : ∀ i, Both (g i)) :
    Both (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using empty n
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact plus (h i) ih

theorem individual (h : Both u) (i : ℕ) : Both (gate i u) ∧ Both (bonus i u) :=
  ⟨⟨h.1.gate i,h.2.gate i⟩,⟨h.1.bonus i,h.2.bonus i⟩⟩

theorem dot_gate (h : Both u) (k : Both v) (i : ℕ) :
    gate i u ⬝ᵥ v ≤ 2 * (u ⬝ᵥ v) := by
  have e : gate i u ⬝ᵥ v ≤ (u + swapPair (i+1) u) ⬝ᵥ v := by
    refine Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right ?_ (k.1 z))
    rw [Pi.add_apply,gate]
    split
    · exact le_add_of_nonneg_right (h.1.pair (i+1) z)
    · exact le_add_of_nonneg_left (h.1 z)
  rw [add_dotProduct] at e
  linarith only [e,max_pair (pair_cover h (i+1)) k.2]

theorem dot_bonus (h : Both u) (k : Both v) (i : ℕ) :
    bonus i u ⬝ᵥ v ≤ 3 * (u ⬝ᵥ v) := by
  have e : Z i u ⬝ᵥ v ≤ u ⬝ᵥ v := by
    refine Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right ?_ (k.1 z))
    rcases spin_pm i z with e | e
    · simp [WordLength.Z,e]
    · simp only [WordLength.Z,e,neg_mul,one_mul]
      exact neg_le_self (h.1 z)
  rw [bonus_eq,add_dotProduct,add_dotProduct]
  linarith only [e,max_pair (pair_cover h i) k.2]

end
end Theory.KitaevCut.WordFraction
