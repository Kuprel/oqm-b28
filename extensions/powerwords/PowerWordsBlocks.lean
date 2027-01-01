import AnchorPowerTest

/-! Two fixed matrices for each length, both independent of the coupling. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PowerWords
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

noncomputable def idle : ∀ n, Mat n
  | 0 => 1
  | n+1 => fromBlocks (idle n + (4:ℝ) • 1) 0 0 (idle n + (4:ℝ) • J n)

noncomputable def move : ∀ n, Mat n
  | 0 => 0
  | n+1 => fromBlocks (move n + (2:ℝ) • 1) (T n) (T n) (move n)

theorem block (ht : 0 < t) (n : ℕ) : step t (n+1) =
    fromBlocks (step t n + (4*(1+t)) • 1) ((2*t) • T n) ((2*t) • T n)
      (step t n + (4:ℝ) • J n) := by
  have e : shift t (n+1) = shift t n + (2+t)^2 := by simp [shift]; ring
  change shift t (n+1) • (1 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) -
    P t 1 (D t n) (T n) * P t 1 (D t n) (T n) = _
  rw [e,P_sq (site ht n),← fromBlocks_one,fromBlocks_smul,sub_eq_add_neg,
    fromBlocks_neg,fromBlocks_add]
  unfold step
  congr 1 <;> module

theorem split (ht : 0 < t) (n : ℕ) : step t n = idle n + (2*t) • move n := by
  induction n with
  | zero =>
    rw [step,D,idle,move,smul_mul_assoc,one_mul,smul_smul,smul_zero,add_zero]
    simp only [shift,Nat.cast_zero,zero_mul,add_zero]
    module
  | succ n ih =>
    rw [block ht,ih,idle,move]
    erw [fromBlocks_smul,fromBlocks_add]
    congr 1 <;> module

end
end Theory.KitaevCut.PowerWords
