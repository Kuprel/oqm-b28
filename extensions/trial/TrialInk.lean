import TrialPacked

/-! Integer polynomials for one of two parity sectors.

The columns of a and b start in this sector. Multiplication by a keeps
the sector, multiplication by b interchanges the two. The scale for a,
b and y is D. The shift in u ensures a nonpositive potential. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Trial
open Matrix Block Cert
noncomputable section

structure Ink where
  a : Code
  b : Code
  y : Code

namespace Ink
variable (p q : Ink)

def D : ℤ := Int.ofNat (Nat.pow 2 106)
def left : E := .rows 106 p.a false
def right : E := .rows 106 p.b false
def lt : E := .rows 106 p.a true
def rt : E := .rows 106 p.b true
def env : E := .rows 112 p.y false
def u : E := .sub p.env (.scale (D*65536) .unit)
def t : E := .add (.mul p.lt q.right) (.mul p.rt q.left)
def j : E := .add (.mul p.lt (.mul (p.t q) p.right)) (.mul p.rt (.mul (q.t p) p.left))
def gram : E := .sub (.sub (.scale (D^2) .unit) (.mul p.lt p.left)) (.mul p.rt p.right)

def residual (a b z : ℤ) : E :=
  .sub
    (.add
      (.add
        (.add
          (.sub (.scale (z*D^5*b^2 - a^2*D^6) .unit)
                (.scale (4*b*(b+a)*D^4) (.mul p.rt p.right)))
          (.scale (4*b^2) (.mul p.rt (.mul (q.j p) p.right))))
        (.scale (2*a*b*D^2) (p.j q)))
      (.scale (b^2*D^5) p.u))
    (.scale (b^2*D^3)
      (.add (.mul p.lt (.mul p.u p.left)) (.mul p.rt (.mul q.u p.right))))

end Ink
end
end Theory.KitaevCut.Trial
