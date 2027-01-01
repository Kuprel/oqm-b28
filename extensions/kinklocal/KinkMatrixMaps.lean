import KinkMatrixTables
import KinkMatrixLayout4

/-!
# Identification of the integer operators at all interpolation nodes
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}
open KinkWindow
variable {a₀ a₁ : ℤ} {X Y : ZM 4 4}

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem layoutL98 : Begin 98 left98 := by
  refine ⟨eq_of (by decide +kernel),eq_of (by decide +kernel),?_⟩
  unfold Signs
  exact eq_of (by decide +kernel)

theorem layoutL130 : Begin 130 left130 := by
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

theorem layoutR130 : Finish 130 right130 := by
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

theorem layoutM130 : Inside 130 core130 := by
  refine ⟨eq_of (by decide +kernel),eq_of (by decide +kernel),?_⟩
  unfold Signs
  exact eq_of (by decide +kernel)

theorem layoutM180 : Inside 180 core180 := by
  refine ⟨eq_of (by decide +kernel),eq_of (by decide +kernel),?_⟩
  unfold Signs
  exact eq_of (by decide +kernel)

end
end Theory.KitaevCut.KinkMatrix
