import WordLengthImage

/-! Control a translated vector by an untranslated one in the Walsh basis. -/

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

def P0 (u : V n) := ∀ z, 0 ≤ u z
def Cover (u v : V n) := ∀ z, |F v z| ≤ F u z
def Both (u : V n) := P0 u ∧ Cover u u

theorem covered (h : P0 (F u)) : Cover u u := fun z => (abs_of_nonneg (h z)).le
theorem freq (h : Both u) : P0 (F u) := fun z => (abs_nonneg _).trans (h.2 z)

theorem combine {d : ℝ} (hd : 0 ≤ d) {a b c e : ℝ} (h : |a| ≤ b) (k : |c| ≤ e) :
    |d*a+c| ≤ d*b+e := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hd]
  exact add_le_add (mul_le_mul_of_nonneg_left h hd) k

theorem total_cover {g f : ℕ → ℝ} (h : ∀ i, |f i| ≤ g i) (n : ℕ) :
    |∑ i ∈ Finset.range n, f i| ≤ ∑ i ∈ Finset.range n, g i :=
  (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)

theorem Cover.X (h : Cover u v) (i : ℕ) : Cover u (WordLength.X i v) := by
  intro z
  rw [FX,Z,abs_mul]
  rcases spin_pm i z with p|p <;> simpa [p] using h z

theorem Cover.gate (h : Cover u v) (i : ℕ) :
    Cover (WordLength.gate i u) (WordLength.gate i v) := by
  intro z
  rw [F_gate,F_gate]
  split <;> exact h _

theorem Cover.bonus (h : Cover u v) (i : ℕ) :
    Cover (WordLength.bonus i u) (WordLength.bonus i v) := by
  intro z
  rw [F_bonus,F_bonus]
  have hg : 0 ≤ 1 + code i z := by rcases code_pm i z with a|a <;> simp [a]
  exact combine hg (h z) (h _)

theorem Cover.idle (h : Cover u v) :
    Cover (PowerWords.idle n *ᵥ u) (PowerWords.idle n *ᵥ v) := by
  intro z
  rw [F_idle,F_idle,add_comm (F v z),add_comm (F u z)]
  exact combine (by norm_num) (total_cover (fun i => h.gate i z) n) (h z)

theorem Cover.move (h : Cover u v) :
    Cover (PowerWords.move n *ᵥ u) (PowerWords.move n *ᵥ v) := by
  intro z
  rw [F_move,F_move]
  exact total_cover (fun i => h.bonus i z) n

theorem P0.X (h : P0 u) (i : ℕ) : P0 (WordLength.X i u) := fun _ => h _
theorem P0.pair (h : P0 u) (i : ℕ) : P0 (swapPair i u) := fun _ => h _

theorem P0.gate (h : P0 u) (i : ℕ) : P0 (WordLength.gate i u) := by
  intro z
  unfold WordLength.gate
  split
  · exact h _
  · exact h.pair _ _

theorem P0.bonus (h : P0 u) (i : ℕ) : P0 (WordLength.bonus i u) := by
  intro z
  have hg : 0 ≤ 1 + spin n i z := by rcases spin_pm i z with a|a <;> simp [a]
  exact add_nonneg (mul_nonneg hg (h z)) (h.pair _ _)

theorem P0.idle (h : P0 u) : P0 (PowerWords.idle n *ᵥ u) := by
  intro z
  rw [idle_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  exact add_nonneg (h z) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => h.gate i z))

theorem P0.move (h : P0 u) : P0 (PowerWords.move n *ᵥ u) := by
  intro z
  rw [move_sum,Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ => h.bonus i z

end
end Theory.KitaevCut.WordLength
