import PartialBasisSector

/-! A common rotation makes the ordinary and mixed bond forms nonnegative. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PartialBasis
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

theorem transport (m n : ℕ) (s : ℝ) (u v : V (n+1+m)) :
    (changeAt m n s *ᵥ u) ⬝ᵥ (both m n *ᵥ (changeAt m n s *ᵥ v)) =
    mass m s * (u ⬝ᵥ (skip (n+1+m) m *ᵥ v)) := by
  rw [mulVec_mulVec,← move,← mulVec_mulVec,pairing]

theorem pos (m n : ℕ) (s : ℝ) (u v : V (n+1+m))
    (hu : clause m n u s) (hv : clause m n v s) :
    0 ≤ u ⬝ᵥ (skip (n+1+m) m *ᵥ v) := by
  apply nonneg_of_mul_nonneg_right _ (mass_pos m s)
  rw [← transport]
  apply Finset.sum_nonneg
  intro i _
  refine mul_nonneg (hu i) (Finset.sum_nonneg ?_)
  exact fun j _ => mul_nonneg (both_nonneg m n i j) (hv j)

theorem bond (m n : ℕ) (u : V (n+1+m)) (ha : aligned m n u) :
    0 ≤ expectation u m := by
  obtain ⟨s,_,hc⟩ := find_angle m n u ha
  exact pos m n s u u hc hc

theorem bounded (m n : ℕ) (u : V (n+1+m)) (ha : 0 ≤ a) (hab : a*b ≤ 1)
    (hf : ∀ i, 0 < entryAt m n u i false)
    (lo : ∀ i, -(a * entryAt m n u i false) ≤ entryAt m n u i true)
    (hi : ∀ i, entryAt m n u i true ≤ b * entryAt m n u i false) :
    0 ≤ expectation u m := by
  have e := (criterion m n u a).mpr (limits
    (f := fun i => entryAt m n u i false)
    (g := fun i => entryAt m n u i true) hf ha hab lo hi)
  exact pos m n a u u e e

theorem witness (m n : ℕ) (u : V (n+1+m)) (hk : expectation u m < 0) :
    (∀ s, ∃ j, (changeAt m n s *ᵥ u) j < 0) ∧
    ((∃ i, entryAt m n u i false ≤ 0) ∨ ∃ i j,
      entryAt m n u i false * entryAt m n u j false +
      entryAt m n u i true * entryAt m n u j true < 0) := by
  constructor
  · intro s
    by_contra! bad
    exact hk.not_ge (pos m n s u u bad bad)
  · by_contra! bad
    exact hk.not_ge (bond m n u bad)

end
end Theory.KitaevCut.PartialBasis
