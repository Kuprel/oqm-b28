import InsetJointCorners

/-!
# Interpolating the storage coefficients inside one cell

Only the first coefficient moves in the first direction. The other
three move in the second direction. Each coefficient and each of its
successor values is affine in the relevant offset.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

structure Cell where
  start : Node
  slope : Node

namespace Cell

def atOffset (D : Cell) (k l : ℕ) : Node :=
  ⟨D.start.a + k * D.slope.a, D.start.b + l * D.slope.b,
   D.start.c + l * D.slope.c, D.start.d + l * D.slope.d⟩

def piece (D : Cell) (i j k l : ℕ) : Patch :=
  ⟨i+j+2,if i = 0 then 2 else 0,if j = 0 then 0 else 2,if j = 0 then 1 else 0,
    D.atOffset k l,D.atOffset (k+1) (l+1)⟩

theorem a_step (D : Cell) (k l : ℕ) :
    val (D.atOffset (k+1) l).a = val (D.atOffset k l).a + val D.slope.a := by
  simp only [atOffset,val]
  push_cast
  ring

theorem f_step (D : Cell) (k l : ℕ) (x y : ℝ) :
    (D.atOffset k (l+1)).form.eval x y =
      (D.atOffset k l).form.eval x y + D.slope.form.eval x y := by
  simp only [atOffset,Node.form,Form.eval,val]
  push_cast
  ring

theorem a_eq (D : Cell) (k l : ℕ) :
    val (D.atOffset k l).a = val D.start.a + k * val D.slope.a := by
  simp only [atOffset,val]
  push_cast
  ring

theorem f_eq (D : Cell) (k l : ℕ) (x y : ℝ) :
    (D.atOffset k l).form.eval x y = D.start.form.eval x y + l * D.slope.form.eval x y := by
  simp only [atOffset,Node.form,Form.eval,val]
  push_cast
  ring

theorem increment (D : Cell) (i j k l : ℕ) (e s t x u v w : ℝ) :
    (D.piece i j k l).test e s t x u v w =
      (D.piece i j 0 0).test e s t x u v w +
        (k:ℝ) * (2000 * (↑(i+j+2:ℕ):ℝ) * val D.slope.a * (s*u^2-(x+u)^2)) +
        (l:ℝ) * (2000 * (↑(i+j+2:ℕ):ℝ) *
          (t*D.slope.form.eval v x - D.slope.form.eval (x+v) w)) := by
  simp only [piece,Patch.test,Patch.change,a_eq,f_eq,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  ring

end Cell

end
end Theory.KitaevCut.Inset.Joint
