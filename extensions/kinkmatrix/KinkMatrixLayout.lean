import KinkMatrixCharge
import KinkMatrixReflect

/-!
# Link the integer columns to the four window inequalities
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

def signRows (p r : ℤ) (X Y : ZM n m) : ZM (n+2) m :=
  stack (stack (scale (4000*r) X) (scale r Y))
    (stack (scale 4000 (raw n X)) (raw n (scale (-1) (plus (charge p n X) Y))))

def Signs (A : ZM (n+2) m) (p r : ℤ) (X Y : ZM n m) : Prop :=
  scale r A = signRows p r X Y

def visible (a : ℝ) (t : ℝ) (x y : V n) :=
  both (both x y) (both (a • walsh n x) (a • walsh n (rem t x y)))

theorem raw_full (X : ZM n m) (x : V m) :
    put (raw n X) x = (f^n)⁻¹ • walsh n (put X x) := by
  rw [← raw_apply,inv_smul_smul₀ (pow_ne_zero _ f_pos.ne')]

theorem signs_at {N : ZM (n+2) m} {p r : ℤ} {X Y : ZM n m}
    (h : Signs N p r X Y) (hr : 0 < r) (x : V m) {y : V n}
    (hy : put Y x = (4000:ℝ) • y) :
    put N x = (4000:ℝ) • visible ((r:ℝ)⁻¹ * (f^n)⁻¹) ((p:ℝ)/1000) (put X x) y := by
  have e := congrArg (fun M => put M x) h
  change put (scale r N) x = put (signRows p r X Y) x at e
  rw [put_scale,signRows,put_stack,put_stack,put_stack,put_scale,put_scale,put_scale,
    raw_full,raw_full,put_scale,put_plus,charge_apply,hy,
    Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_one,neg_one_smul,
    ← smul_add,← smul_neg,wscale] at e
  have hp : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← inv_smul_smul₀ hp (put N x),e,visible]
  simp only [← both_scale,rem]
  rw [mul_comm (4000:ℝ) (r:ℝ),mul_smul,inv_smul_smul₀ hp,inv_smul_smul₀ hp]
  congr 2 <;> module

end
end Theory.KitaevCut.KinkMatrix
