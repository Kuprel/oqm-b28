import KinkRangeUniform
import KinkMatrixResult

/-!
# The long range contribution at a putative second transition
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkRange
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut Turn
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}

theorem covered : ∀ᶠ n in atTop, KinkWindow.covered n := by
  filter_upwards [range] with n hn
  intro t h _ _ _
  exact KinkMatrix.local_forms (hn t h).1 (hn t h).2

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (h : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, failure n := by
  filter_upwards [range,Kink.necessary hp h,eventually_ge_atTop 3] with n hn hf hs
  obtain ⟨t,ht,_,u,hu,he,_⟩ := hf
  obtain ⟨ha,hb⟩ := hn t ht
  have k := KinkMatrix.adjacent_bound ha hb hs hu
  exact ⟨t,ht,⟨ha,hb⟩,u,hu,sub_pos.mpr k,by linarith only [he]⟩

theorem single (hb : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    ∀ u, Good (D t n) u 0 → 0 ≤ blocks distant n u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply KinkWindow.single hp covered
  exact hb.mono fun _ h t ht _ => h t ht

theorem single_of_slack (hb : ∃ᶠ n in atTop, ¬ failure n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra h
  obtain ⟨_,hn,hf⟩ := (hb.and_eventually (necessary hp h)).exists
  exact hn hf

end
end Theory.KitaevCut.KinkRange
