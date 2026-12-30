import InsetJointLocal

/-!
# Subtracting the square of the combined output
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

def Four.combine (A B : Four) (c d : ℤ) : Four :=
  ⟨c*A.xx-d*B.xx,c*A.xu-d*B.xu,c*A.xv-d*B.xv,c*A.xw-d*B.xw,
   c*A.uu-d*B.uu,c*A.uv-d*B.uv,c*A.uw-d*B.uw,c*A.vv-d*B.vv,c*A.vw-d*B.vw,c*A.ww-d*B.ww⟩

theorem Four.combine_eval (A B : Four) (c d : ℤ) (x u v w : ℝ) :
    (A.combine B c d).eval x u v w = c*A.eval x u v w - d*B.eval x u v w := by
  simp only [combine,eval]
  push_cast
  ring

namespace Patch

def square (L : Patch) (e : ℤ) : Four :=
  let p := L.p*P
  let q := L.q*P
  ⟨p^2,p*e,-p*e,p*q,e^2,-e^2,e*q,e^2,-e*q,q^2⟩

theorem square_eq (L : Patch) (e : ℤ) (x u v w : ℝ) :
    (L.square e).eval x u v w = (P:ℝ)^2 * (val e*(u-v)+L.p*x+L.q*w)^2 := by
  simp only [square,Four.eval,val]
  push_cast
  have := p_pos
  field_simp
  ring

def block (L : Patch) (e t : ℤ) :=
  (L.base lowSq t).combine (L.square e) (2000*L.size) (2000+3*(L.size:ℤ))

theorem integer {L : Patch} {e t : ℤ} (h : (L.block e t).good = true) (x u v w : ℝ) :
    0 ≤ L.test (val e) (val lowSq) (val t) x u v w := by
  have h1 := Four.positive h x u v w
  rw [block,Four.combine_eval,base_eq,square_eq] at h1
  push_cast at h1
  apply nonneg_of_mul_nonneg_right _ (pow_pos p_pos 2)
  unfold test
  linarith only [h1]

end Patch

end
end Theory.KitaevCut.Inset.Joint
