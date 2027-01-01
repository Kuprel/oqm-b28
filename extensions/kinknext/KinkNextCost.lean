import KinkNextWindow
import KinkMatrixVisible

/-! Evaluate a two-bit signed energy after summing over the remaining coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkNext
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
open KinkWindow

open KinkMatrix

def pinRows (X : ZM n m) :=
  KinkMatrix.prod (KinkMatrix.flip X) (plus (scale 8000 (swap n X)) (charge 0 n X))

theorem pinRows_at (X : ZM n m) (x : V m) :
    bil x (pinRows X) x = 4000 * pin (put X x) (put X x) := by
  rw [pinRows,bil,KinkMatrix.mul]
  change bil x (KinkMatrix.flip X) _ = _
  rw [turn,put_plus,put_scale,swap_apply,charge_apply,pin,Kink.edge,base,
    dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  norm_num
  ring

theorem cost_scale (x : V n) (a : ℝ) : cost n (a • x) = a^2 * cost n x := by
  induction n with
  | zero => simp only [cost,pin,base,Kink.edge,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul];ring
  | succ n ih =>
    cases n with
    | zero => simp only [cost,pin,base,Kink.edge,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul];ring
    | succ n =>
      cases n with
      | zero => simp only [cost,pin,base,Kink.edge,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul];ring
      | succ n => rw [cost,avg_scale,ih,cost];ring

noncomputable def rows : ∀ n, ZM n m → ZM m m
  | 0, X => pinRows X
  | 1, X => pinRows X
  | 2, X => pinRows X
  | n+3, X => rows (n+2) (sumLast (n+2) X)

theorem rows_at (X : ZM n m) (x : V m) :
    bil x (rows n X) x = 4000 * 2^(n-2) * cost n (put X x) := by
  induction n with
  | zero => rw [rows,pinRows_at,cost];norm_num
  | succ n ih =>
    cases n with
    | zero => rw [rows,pinRows_at,cost];norm_num
    | succ n =>
      cases n with
      | zero => rw [rows,pinRows_at,cost];norm_num
      | succ n =>
        rw [rows,ih,sumLast_apply,cost_scale,cost_step (put X x)]
        rw [show n+1+1-2 = n by omega,show n+1+1+1-2 = n+1 by omega,pow_succ]
        ring

def stop (X : ZM 5 m) :=
  let U := fst X
  let V := fst U
  let Y := fst V
  let Z := fst Y
  plus (rows 4 (snd X)) (plus (scale 2 (rows 3 (snd U))) (scale 4
    (plus (rows 2 (snd V)) (plus (rows 1 (snd Y)) (plus (rows 0 (snd Z)) (rows 0 (fst Z)))))))

theorem zero_cost (x : V 0) : cost 0 x = short x := by
  rw [short,vac,blocks,cost,pin_zero,sq,add_zero]

theorem stop_at (X : ZM 5 m) (x : V m) :
    bil x (stop X) x = 16000 * short (put X x) := by
  simp only [stop,p_plus,p_scale,rows_at,put_fst,put_snd,Int.cast_ofNat]
  simp only [short_step,zero_cost]
  norm_num
  ring

end
end Theory.KitaevCut.KinkNext
