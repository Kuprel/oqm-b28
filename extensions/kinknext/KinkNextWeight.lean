import KinkNextCost
import KinkNextTables

/-! Identify the three signed target forms by integer reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkNext
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
open KinkWindow

open KinkMatrix
set_option maxHeartbeats 800000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem left_weight (x : V 5) : bil x leftTarget x = 0 := by
  have h : leftTarget = empty 5 5 := eq_of (by decide +kernel)
  rw [h,bil,put_empty,dotProduct_zero]

theorem right_weight (x : V 5) : bil x rightTarget x = 8 * short x := by
  have h : scale 2000 rightTarget = stop (ident 5) := eq_of (by decide +kernel)
  have p := stop_at (ident 5) x
  rw [← h,p_scale,put_ident,Int.cast_ofNat] at p
  linarith only [p]

theorem main_weight (x y : V 6) :
    bil (both x y) coreTarget (both x y) = 8 * cost 5 (hi x) := by
  have h : scale 4000 coreTarget = rows 5 (snd (fst (ident 7))) := eq_of (by decide +kernel)
  have p := rows_at (snd (fst (ident 7))) (both x y)
  rw [← h,p_scale,put_snd,put_fst,put_ident,lo_both,Int.cast_ofNat] at p
  norm_num at p
  linarith only [p]

end
end Theory.KitaevCut.KinkNext
