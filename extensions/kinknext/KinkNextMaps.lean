import KinkNextTables
import KinkNextLayout

/-! Identification of all six endpoint maps. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkNext
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
open KinkWindow

open KinkMatrix
set_option maxHeartbeats 1400000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem layoutL98 : Begin 98 left98 := by
  refine ⟨eq_of (by decide +kernel),eq_of (by decide +kernel),?_⟩
  unfold Signs
  exact eq_of (by decide +kernel)

theorem layoutL180 : Begin 180 left180 := by
  refine ⟨eq_of (by decide +kernel),eq_of (by decide +kernel),?_⟩
  unfold Signs
  exact eq_of (by decide +kernel)

theorem layoutR98 : Finish 98 right98 := by
  refine ⟨eq_of (by decide +kernel),eq_of (by decide +kernel),?_⟩
  unfold Signs
  exact eq_of (by decide +kernel)

theorem layoutR180 : Finish 180 right180 := by
  refine ⟨eq_of (by decide +kernel),eq_of (by decide +kernel),?_⟩
  unfold Signs
  exact eq_of (by decide +kernel)

theorem layoutM98 : Inside 98 core98 := by
  refine ⟨eq_of (by decide +kernel),eq_of (by decide +kernel),?_⟩
  unfold Signs
  exact eq_of (by decide +kernel)

theorem layoutM180 : Inside 180 core180 := by
  refine ⟨eq_of (by decide +kernel),eq_of (by decide +kernel),?_⟩
  unfold Signs
  exact eq_of (by decide +kernel)

end
end Theory.KitaevCut.KinkNext
