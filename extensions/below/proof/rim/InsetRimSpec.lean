import InsetRimLayout

/-!
# The long linear system from a short basis and a rational auxiliary system
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Theory.KitaevCut.Inset.Ends.Line.Rim
open Matrix Machine.Iron.Coef

structure Spec (I K : Type) where
  a : Basis I
  b : Basis K
  T : Matrix I K ℝ
  Y : Matrix I I ℝ
  l : Bool
  e : ℝ

def layerOdd (l : Bool) (i : ℕ) : Bool := i == 2 || i == 3 || (i == 4 && l)

namespace Spec
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (z : Spec I K)
noncomputable section
def tag : High z.l I K → ℝ := Sum.elim
  (fun x => polarity (layerOdd z.l x.1.val) * z.a.tag x.2)
  (fun k => polarity z.l * z.b.tag k)

def U := gram z.a z.b * z.Tᵀ
def V := (gram z.a z.b)ᵀ * z.Y

def launch := fill z.l z.a.initial 0 0 (z.U * z.a.initial) 0 0 (z.V * z.a.initial)

def impulse (d : Bool) : Matrix I (High z.l I K) ℝ :=
  let R : Chart I K (High z.l I K) := route z.l
  let X := z.a.trans (!d) * R.low
  if z.l then
    (-sign [d]) • marked z.a ((z.e+2) • X - (2:ℝ) •
      ((z.a.trans (!d)*z.a.trans false) * R.ap false))
  else
    -marked z.a (z.e • X - (if d then
      (2:ℝ) • ((z.a.trans true*z.a.trans true) * R.ap false +
        (z.a.trans true*z.a.trans false) * R.ap true) else 0))

def extension (d : Bool) : Matrix I (High z.l I K) ℝ :=
  let R : Chart I K (High z.l I K) := route z.l
  z.a.trans d * R.front + (z.U * z.a.trans d) * R.low + z.impulse d

def mask : Matrix I (High z.l I K) ℝ :=
  let R : Chart I K (High z.l I K) := route z.l
  if z.l then z.a.trans false * R.ap false
  else z.a.trans true * R.ap false + z.a.trans false * R.ap true

def shift (d : Bool) :=
  let R : Chart I K (High z.l I K) := route z.l
  fill z.l
    (z.a.trans d * R.low)
    (if d then 0 else R.low) (if d then R.low else 0)
    (z.extension d)
    (if d then z.mask else 0) (if d then 0 else z.mask)
    (z.b.trans d * R.rear + (z.V * z.a.trans d) * R.low)

def system : Basis (High z.l I K) where
  initial := z.launch
  trans := z.shift
  read := z.a.read * (route (I := I) (K := K) z.l).low
  tag := z.tag

def side : SideData I K (High z.l I K) := ⟨z.a,z.b,z.system,route z.l,z.T,z.Y⟩

omit [Fintype I] [DecidableEq I] in
theorem marked_vec {W : Type} [Fintype W] (a : Basis I) (X : Matrix I W ℝ)
    (x : W → ℝ) (i : I) :
    (marked a X *ᵥ x) i = a.tag i * (X *ᵥ x) i := by
  simp only [marked,mulVec,dotProduct,of_apply,Finset.mul_sum,_root_.mul_assoc]

theorem impulse_vec (x : High z.l I K → ℝ) (d : Bool) :
    z.impulse d *ᵥ x = forcing z.a z.l z.e d (z.side.route.low *ᵥ x)
      (z.side.trim0 x) (z.side.swap0 x) := by
  funext i
  simp only [impulse,forcing,SideData.trim0,SideData.swap0,side]
  split <;> cases d <;>
    simp only [Bool.not_false,Bool.not_true,sign,Bool.false_eq_true,↓reduceIte,
      smul_mulVec,Pi.smul_apply,smul_eq_mul,neg_mulVec,Pi.neg_apply,marked_vec,sub_mulVec,
      add_mulVec,Pi.add_apply,Pi.sub_apply,← mulVec_mulVec,Matrix.mulVec_add,Matrix.mulVec_sub,
      zero_mulVec,Pi.zero_apply] <;> ring

end
end Spec
end Theory.KitaevCut.Inset.Ends.Line.Rim
