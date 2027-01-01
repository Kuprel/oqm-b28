import Interval98Bracket
import KinkWindowTest

/-!
# Eventual coverage of the interior between the two extremal cut roots
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkRange
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut Turn
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}

theorem range :
    ∀ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
      49 / 500 ≤ t ∧ t ≤ 9 / 50 := by
  have h := Count.Interval98.bracket.2.2.1
  have h' : lastLimit < 9/50 := by linarith only [h]
  filter_upwards [lastRoot_tendsto.eventually (gt_mem_nhds h')] with n hn
  intro t ht
  exact ⟨Count.Interval98.limit_lower.trans ((rootLimit_lt n).trans ht.1).le,
    (ht.2.trans hn).le⟩

def failure (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), t ∈ Icc (49/500 : ℝ) (9/50) ∧
    ∃ u, Good (D t n) u 0 ∧ 0 < core u - 3 * blocks adjacent n u ∧
      core u - 3 * blocks adjacent n u ≤ -blocks distant n u

end
end Theory.KitaevCut.KinkRange
