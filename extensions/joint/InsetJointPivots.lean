import InsetJointLower

/-!
# An integer check for a four-variable quadratic form

Three successive completions of squares need only integer signs.
Each compression multiplies the remainder by its positive pivot.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

structure Two where
  xx : ℤ
  xy : ℤ
  yy : ℤ

def Two.good (a : Two) : Bool := decide (0 < a.xx) && decide (a.xy^2 < a.xx*a.yy)

def Two.eval (a : Two) (x y : ℝ) := a.xx*x^2+2*a.xy*x*y+a.yy*y^2

theorem Two.positive {a : Two} (h : a.good = true) (x y : ℝ) : 0 ≤ a.eval x y := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : (0:ℝ) < a.xx := by exact_mod_cast h.1
  have hb : (a.xy:ℝ)^2 < a.xx*a.yy := by exact_mod_cast h.2
  apply nonneg_of_mul_nonneg_left _ ha
  rw [show a.eval x y * a.xx = (a.xx*x+a.xy*y)^2 + ((a.xx:ℝ)*a.yy-a.xy^2)*y^2 by
    unfold eval; ring]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg _))

structure Three where
  xx : ℤ
  xy : ℤ
  xz : ℤ
  yy : ℤ
  yz : ℤ
  zz : ℤ

def Three.rest (a : Three) : Two :=
  ⟨a.xx*a.yy-a.xy^2,a.xx*a.yz-a.xy*a.xz,a.xx*a.zz-a.xz^2⟩

def Three.good (a : Three) := decide (0 < a.xx) && a.rest.good

def Three.eval (a : Three) (x y z : ℝ) :=
  a.xx*x^2 + 2*x*(a.xy*y+a.xz*z) + a.yy*y^2+2*a.yz*y*z+a.zz*z^2

theorem Three.positive {a : Three} (h : a.good = true) (x y z : ℝ) : 0 ≤ a.eval x y z := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : (0:ℝ) < a.xx := by exact_mod_cast h.1
  apply nonneg_of_mul_nonneg_left _ ha
  rw [show a.eval x y z * a.xx = (a.xx*x+a.xy*y+a.xz*z)^2 + a.rest.eval y z by
    unfold eval rest Two.eval; push_cast; ring]
  exact add_nonneg (sq_nonneg _) (Two.positive h.2 y z)

structure Four where
  xx : ℤ
  xu : ℤ
  xv : ℤ
  xw : ℤ
  uu : ℤ
  uv : ℤ
  uw : ℤ
  vv : ℤ
  vw : ℤ
  ww : ℤ

def Four.rest (a : Four) : Three :=
  ⟨a.xx*a.uu-a.xu^2,a.xx*a.uv-a.xu*a.xv,a.xx*a.uw-a.xu*a.xw,
   a.xx*a.vv-a.xv^2,a.xx*a.vw-a.xv*a.xw,a.xx*a.ww-a.xw^2⟩

def Four.good (a : Four) := decide (0 < a.xx) && a.rest.good

def Four.eval (a : Four) (x u v w : ℝ) :=
  a.xx*x^2+2*x*(a.xu*u+a.xv*v+a.xw*w) + a.uu*u^2+2*u*(a.uv*v+a.uw*w) +
    a.vv*v^2+2*a.vw*v*w+a.ww*w^2

theorem Four.positive {a : Four} (h : a.good = true) (x u v w : ℝ) : 0 ≤ a.eval x u v w := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : (0:ℝ) < a.xx := by exact_mod_cast h.1
  apply nonneg_of_mul_nonneg_left _ ha
  rw [show a.eval x u v w * a.xx = (a.xx*x+a.xu*u+a.xv*v+a.xw*w)^2 + a.rest.eval u v w by
    unfold eval rest Three.eval; push_cast; ring]
  exact add_nonneg (sq_nonneg _) (Three.positive h.2 u v w)

end
end Theory.KitaevCut.Inset.Joint
