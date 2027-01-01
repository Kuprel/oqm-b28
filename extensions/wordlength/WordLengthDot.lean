import WordLengthCone

/-! Ordinary and transformed positivity bound a translated correlation. -/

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

theorem max_pair {a b : V n} (h : Cover u a) (k : Cover v b) :
    a ⬝ᵥ b ≤ u ⬝ᵥ v := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  rw [← F_dot,← F_dot]
  refine Finset.sum_le_sum fun z _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (h z) (k z) (abs_nonneg _) ((abs_nonneg _).trans (h z))

theorem P0.dot (h : P0 u) (k : P0 v) : 0 ≤ u ⬝ᵥ v :=
  Finset.sum_nonneg fun z _ => mul_nonneg (h z) (k z)

theorem spin_corr (h : Both u) (k : Both v) (i : ℕ) : 0 ≤ Z i u ⬝ᵥ v := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℝ) < 2^n)
  rw [← F_dot,FZ]
  exact ((freq h).X i).dot (freq k)

theorem gate_lower (h : Both u) (k : Both v) (i : ℕ) :
    (u ⬝ᵥ v) ≤ 2 * (gate i u ⬝ᵥ v) := by
  have aux : u ⬝ᵥ v + Z i u ⬝ᵥ v ≤ 2 * (gate i u ⬝ᵥ v) := by
    rw [dotProduct,dotProduct,dotProduct,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    rcases spin_pm i z with e|e
    · simp only [gate,Z,e,↓reduceIte];apply le_of_eq; ring
    · norm_num [gate,Z,e]
      nlinarith only [mul_nonneg (h.1.pair (i+1) z) (k.1 z)]
  linarith only [aux,spin_corr h k i]

theorem bonus_lower (h : Both u) (k : Both v) (i : ℕ) :
    u ⬝ᵥ v ≤ bonus i u ⬝ᵥ v := by
  rw [bonus_eq,add_dotProduct,add_dotProduct]
  exact (le_add_of_nonneg_right (spin_corr h k i)).trans
    (le_add_of_nonneg_right ((h.1.pair i).dot k.1))

theorem idle_lower (h : Both u) (k : Both v) :
    (2*(n:ℝ) + 1)*(u ⬝ᵥ v) ≤ (idle n *ᵥ u) ⬝ᵥ v := by
  have a := Finset.sum_le_sum (s := Finset.range n) (fun i _ => gate_lower h k i)
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a
  rw [idle_sum,add_dotProduct,smul_dotProduct,smul_eq_mul,sum_dotProduct]
  linarith only [a]

theorem move_lower (h : Both u) (k : Both v) :
    (n:ℝ)*(u ⬝ᵥ v) ≤ (move n *ᵥ u) ⬝ᵥ v := by
  have a := Finset.sum_le_sum (s := Finset.range n) (fun i _ => bonus_lower h k i)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a
  rw [move_sum,sum_dotProduct]
  exact a

end
end Theory.KitaevCut.WordLength
