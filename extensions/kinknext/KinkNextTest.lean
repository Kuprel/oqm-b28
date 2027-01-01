import KinkNextResult
import KinkRangeUniform

/-! A second transition needs a negative contribution from separations at least three. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkNext
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
open KinkWindow

open Turn

def obstruction (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), t ∈ Icc (49/500 : ℝ) (9/50) ∧
    ∃ u, Good (D t n) u 0 ∧ 0 < short u ∧ short u ≤ -blocks later n u

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, obstruction n := by
  obtain ⟨k,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  filter_upwards [KinkRange.range,eventually_ge_atTop k,eventually_ge_atTop 5] with n hr hn hs
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  obtain ⟨ha,hb⟩ := hr _ (h.inside j)
  exact ⟨_,h.inside j,⟨ha,hb⟩,u,hu,needed ha hb hs hu hl⟩

theorem single_of_slack (hb : ∃ᶠ n in atTop, ¬ obstruction n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra h
  obtain ⟨_,hn,hf⟩ := (hb.and_eventually (necessary hp h)).exists
  exact hn hf

theorem single (hb : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    t ∈ Icc (49/500 : ℝ) (9/50) →
    ∀ u, Good (D t n) u 0 → 0 ≤ blocks later n u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_slack hp
  refine hb.mono ?_
  rintro n ok ⟨t,ht,hi,u,hu,hg,hl⟩
  exact hg.not_ge (hl.trans (neg_nonpos.mpr (ok t ht hi u hu)))

end
end Theory.KitaevCut.KinkNext
