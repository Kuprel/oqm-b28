import KinkNextLocal
import KinkNextWeight
import KinkNextMaps
import KinkNextCore98
import KinkNextLeft98
import KinkNextRight98

/-! An unconditional estimate including separations one and two at every length from five free bits. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkNext
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
open KinkWindow

open Turn
attribute [local irreducible] PackForm.Good KinkMatrix.nn KinkMatrix.every KinkMatrix.atPoint
  KinkMatrix.bil KinkMatrix.read
set_option maxRecDepth 8192

theorem segment (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t = 1) :
    Window6 (s*param 98+t*param 180) (Q s t q98 q180) :=
  ⟨left_check hs ht he layoutL98 layoutL180 left98Good left_weight,
   main_check hs ht he layoutM98 layoutM180 core98Good main_weight,
   right_check hs ht he layoutR98 layoutR180 right98Good right_weight⟩

theorem forms (hl : 49 / 500 ≤ t) (hr : t ≤ 9 / 50) : ∃ Q, Window6 t Q := by
  have g := segment (s := (180-1000*t)/82) (t := (1000*t-98)/82)
    (by linarith) (by linarith) (by ring)
  have e : (180-1000*t)/82*param 98+(1000*t-98)/82*param 180 = t := by
    norm_num [param]
    ring
  rw [e] at g
  exact ⟨_,g⟩

theorem positive (hl : 49 / 500 ≤ t) (hr : t ≤ 9 / 50) (hn : 5 ≤ n)
    (hu : Good (D t n) u 0) : 0 < short u := by
  obtain ⟨_,g⟩ := forms hl hr
  exact g.bound (by linarith) hn hu

theorem through_two (hl : 49 / 500 ≤ t) (hr : t ≤ 9 / 50) (hn : 5 ≤ n)
    (hu : Good (D t n) u 0) :
    3 * blocks adjacent n u < core u + blocks second n u := by
  have h := positive hl hr hn hu
  rw [short_eq] at h
  linarith only [h]

theorem needed (hl : 49 / 500 ≤ t) (hr : t ≤ 9 / 50) (hn : 5 ≤ n)
    (hu : Good (D t n) u 0) (hs : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    0 < short u ∧ short u ≤ -blocks later n u := by
  have ht : 0 < t := by linarith
  refine ⟨positive hl hr hn hu,?_⟩
  linarith only [slope_eq ht hu,mul_nonpos_of_nonneg_of_nonpos ht.le hs]

theorem long_negative (hl : 49 / 500 ≤ t) (hr : t ≤ 9 / 50) (hn : 5 ≤ n)
    (hu : Good (D t n) u 0) (hs : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    blocks later n u < 0 :=
  neg_pos.mp ((needed hl hr hn hu hs).1.trans_le (needed hl hr hn hu hs).2)

end
end Theory.KitaevCut.KinkNext
