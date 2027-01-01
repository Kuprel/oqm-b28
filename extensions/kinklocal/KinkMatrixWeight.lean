import KinkMatrixLocal
import KinkMatrixTables

/-!
# Evaluation of the three target forms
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

set_option maxRecDepth 16384
set_option maxHeartbeats 100000000
set_option Elab.async false

def cost0 (X : ZM 0 m) := scale 8 (gram X)
def cost1 (X : ZM 1 m) :=
  scale 4 (sub (gram (sumLast 0 X)) (scale 3 (gram (sub (fst X) (snd X)))))
def cost2 (X : ZM 2 m) := cost1 (sumLast 1 X)
def cost3 (X : ZM 3 m) := cost2 (sumLast 2 X)

def stop (X : ZM 3 m) :=
  plus (scale 2 (plus (cost0 (fst (fst (fst X)))) (plus
    (cost0 (snd (fst (fst X)))) (cost1 (snd (fst X)))))) (cost2 (snd X))

theorem gram0 (X : ZM 0 m) (x : V m) : bil x (gram X) x = (put X x ())^2 := by
  rw [gram,bil,mul]
  change bil x (flip X) (put X x) = _
  rw [turn,scalar,sq]

theorem fee1 (x : V 1) :
    fee x = (lo x () + hi x ())^2 / 2 - 3 * ((lo x () - hi x ())^2 / 2) := by
  change 2 * ((lo x () + hi x ()) / 2)^2 - 3 * ((lo x () - hi x ())^2 / 2) = _
  ring

theorem fee_double (x : V 1) : fee ((2:ℝ) • x) = 4 * fee x := by
  rw [fee1,fee1]
  change (2 * lo x () + 2 * hi x ())^2 / 2 - 3 * ((2 * lo x () - 2 * hi x ())^2 / 2) = _
  ring

theorem cost_zero (X : ZM 0 m) (x : V m) :
    bil x (cost0 X) x = 8 * fee (put X x) := by
  rw [cost0,p_scale,gram0,fee,Kink.weight,adjacent]
  norm_num

theorem cost_one (X : ZM 1 m) (x : V m) :
    bil x (cost1 X) x = 8 * fee (put X x) := by
  rw [cost1,p_scale,p_sub,p_scale,gram0,gram0,sumLast_apply,put_sub,put_fst,put_snd,fee1]
  generalize put X x = v
  norm_num only [Int.cast_ofNat]
  change 4 * ((2 * ((lo v () + hi v ()) / 2))^2 - 3 * (lo v () - hi v ())^2) = _
  ring

theorem cost_two (X : ZM 2 m) (x : V m) :
    bil x (cost2 X) x = 16 * fee (put X x) := by
  rw [cost2,cost_one,sumLast_apply,fee_double,fee_step (put X x)]
  ring

theorem cost_three (X : ZM 3 m) (x : V m) :
    bil x (cost3 X) x = 32 * fee (put X x) := by
  rw [cost3,cost_two,sumLast_apply,fee_step,avg_scale,fee_double,fee_step (put X x),
    fee_step (avg 2 (put X x))]
  ring

theorem near_zero (x : V 0) : near x = fee x := by
  rw [near,core,blocks,blocks,fee,Kink.weight,adjacent]
  simp [vac]

theorem stop_at (X : ZM 3 m) (x : V m) :
    bil x (stop X) x = 16 * near (put X x) := by
  simp only [stop,p_plus,p_scale,cost_zero,cost_one,cost_two,put_fst,put_snd,Int.cast_ofNat]
  rw [near_step,near_step,near_step,near_zero]
  ring

theorem left_weight : LeftWeight leftTarget := by
  have h : leftTarget = empty 3 3 := eq_of (by decide +kernel)
  intro x
  rw [h,bil,put_empty,dotProduct_zero]

theorem right_weight : RightWeight rightTarget := by
  have h : scale 2 rightTarget = stop (ident 3) := eq_of (by decide +kernel)
  intro x
  have p := stop_at (ident 3) x
  rw [← h,p_scale,put_ident,Int.cast_ofNat] at p
  linarith only [p]

theorem main_weight : MainWeight coreTarget := by
  have h : scale 4 coreTarget = cost3 (snd (fst (ident 5))) := eq_of (by decide +kernel)
  intro x y
  have p := cost_three (snd (fst (ident 5))) (both x y)
  rw [← h,p_scale,put_snd,put_fst,put_ident,lo_both,Int.cast_ofNat] at p
  linarith only [p]

end
end Theory.KitaevCut.KinkMatrix
