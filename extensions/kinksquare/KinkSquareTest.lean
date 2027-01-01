import KinkSquareLoss

/-!
# Necessary losses at all sufficiently large sizes if the zero set has a gap
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.KinkSquare
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}


open Turn

def failure (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧ ∃ u, Good (D t n) u 0 ∧
    (scale n t+1)*core u ≤ scale n t ∧
    1 / (scale n t+1) ≤ blocks adjacent n u + blocks rest n u ∧
    (∀ r : ℝ, 0 ≤ r → (r+1)^2 * core u + (r-3)^2 * blocks adjacent n u ≤ r^2 + scale n t) ∧
    (0 ≤ core u - 3 * blocks adjacent n u →
      core u + 9 * blocks adjacent n u - 16 * core u * blocks adjacent n u ≤
        scale n t * (1-core u-blocks adjacent n u)) ∧
    (∀ j ≤ n, BondMoment.slope u j +
      2 * MarkedOverlap.front u j + 2 * MarkedOverlap.front u (n-j) ≤ 0)

theorem local_failure (hi : t ∈ Ioo (firstRoot n) (lastRoot n)) (ht : 0 < t)
    (hu : Good (D t n) u 0) (hw : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) : failure n := by
  have hz := mul_nonpos_of_nonneg_of_nonpos ht.le hw
  refine ⟨t,hi,ht,u,hu,cap ht hu hw,missing ht hu hw,fun _ => family ht hu hw,
    fun h => necessary_at hu h ?_,fun j hj => ?_⟩
  · rw [Kink.root ht hu] at hz
    linarith only [hz]
  · rw [← MarkedOverlap.center hj ht hu]
    exact hz

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, failure n := by
  obtain ⟨k,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  exact local_failure (h.inside j) (h.falls j).pos hu hl

theorem single (h : ∃ᶠ n in atTop, ¬ failure n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,hn,hf⟩ := (h.and_eventually (necessary hp fail)).exists
  exact hn hf

theorem single_core (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 → scale n t < (scale n t+1)*core u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,b,-⟩ := (h.and_eventually (necessary hp fail)).exists
  exact b.not_gt (ok t hi ht u hu)

theorem single_weights (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 →
      ∃ r : ℝ, 0 ≤ r ∧ r^2 + scale n t <
        (r+1)^2 * core u + (r-3)^2 * blocks adjacent n u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,-,-,b,-⟩ := (h.and_eventually (necessary hp fail)).exists
  obtain ⟨r,hr,hr'⟩ := ok t hi ht u hu
  exact (b r hr).not_gt hr'

end
end Theory.KitaevCut.KinkSquare
