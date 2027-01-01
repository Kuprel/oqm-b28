import AnchorPowerLimit

/-! A single failure forces failure for every sufficiently high power. -/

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

open PartialBasis

theorem continuous (m n : ℕ) (z : Label m n) : Continuous fun w => moment m n w z := by
  have cc := (continuous_const (y := changeAt m n 0)).matrix_mulVec
    (continuous_id (X := V (n+1+m)))
  have h (y : Label m n) (i : Bool) : Continuous fun w => entryAt m n w y i :=
    (continuous_apply _).comp cc
  exact ((h _ _).mul (h _ _)).add ((h _ _).mul (h _ _))

theorem sign (m n : ℕ) (ht : 0 < t) (u : V (n+1+m))
    (hu : Good (D t (n+1+m)) u 0) (z : Label m n) (hz : moment m n u z < 0) :
    ∀ᶠ j : ℕ in atTop, moment m n ((step t (n+1+m) ^ j) *ᵥ start (n+1+m)) z < 0 := by
  have pos := hu.pos (site ht _).neg (site ht _).conn (vac _)
  have neg : moment m n (u (vac _) • u) z < 0 := by
    rw [rescale]
    exact mul_neg_of_pos_of_neg (pow_pos pos 2) hz
  have hl := (continuous m n z).continuousAt.tendsto.comp (limit ht hu)
  refine (hl.eventually (gt_mem_nhds neg)).mono ?_
  intro j h
  change moment m n (orbit t (n+1+m) j) z < 0 at h
  rw [orbit,rescale] at h
  exact lt_of_not_ge fun e => h.not_ge (mul_nonneg (sq_nonneg _) e)

theorem passed (m n : ℕ) (ht : 0 < t) (u : V (n+1+m))
    (hu : Good (D t (n+1+m)) u 0) (z : Label m n)
    (h : ∃ᶠ j : ℕ in atTop, 0 ≤ moment m n ((step t (n+1+m) ^ j) *ᵥ start (n+1+m)) z) :
    0 ≤ moment m n u z := by
  by_contra! hneg
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (sign m n ht u hu z hneg)).exists
  exact bad.not_ge ok

end
end Theory.KitaevCut.AnchorPower
