import AnchorPowerDiagonal

/-! A shift with at least one unit of slack at every vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.AnchorPower
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorAngle

def shift (t : ℝ) (n : ℕ) := 1+(t-1)^2 + n*(2+t)^2

theorem shift_pos (t : ℝ) (n : ℕ) : 0 < shift t n := by unfold shift; positivity

theorem bound (ht : 0 < t) : ∀ n, ∀ x, (D t n * D t n) x x ≤ shift t n - 1
  | 0, x => by
    rw [D,smul_mul_assoc,one_mul,Matrix.smul_apply,Matrix.smul_apply,one_apply_eq]
    simp [shift,sq]
  | n+1, x => by
    change Cube n ⊕ Cube n at x
    change (P t 1 (D t n) (T n) * P t 1 (D t n) (T n)) x x ≤ _
    rw [P_sq (site ht n)]
    have e : shift t (n+1) = shift t n + (2+t)^2 := by simp [shift]; ring
    rw [e]
    rcases x with (x|x) <;> simp only [fromBlocks_apply₁₁,fromBlocks_apply₂₂,Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, one_apply_eq, smul_eq_mul]
    · linarith [bound ht n x]
    · linarith [bound ht n x, (site ht n).jpos x x]

def step (t : ℝ) (n : ℕ) : Mat n := shift t n • 1 - D t n * D t n

theorem entries (ht : 0 < t) (n : ℕ) (x y : Cube n) :
    (1 : Mat n) x y ≤ step t n x y := by
  rw [step,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases e : x = y
  · subst y
    rw [one_apply_eq]
    linarith only [bound ht n x]
  · rw [one_apply_ne e]
    linarith only [(site ht n).neg x y e]

theorem control (ht : 0 < t) (n : ℕ) (v : V n) :
    q (D t n) v ≤ 2 * (shift t n - 1) * (v ⬝ᵥ v) :=
  upper (site ht n).dsym (site ht n).neg _ (bound ht n) v

end
end Theory.KitaevCut.AnchorPower
