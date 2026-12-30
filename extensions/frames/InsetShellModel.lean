import InsetShellSparse

/-!
# The two multiplier matrices and their mixed system

Only the bases and the multiplier weights of this auxiliary model enter
the overlap theorem. The remaining fields are filled with zeros.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Inset.Machine.Shell.Data
open Ends Guard Matrix KitaevCheck
noncomputable section

variable (D : Data)

def a := D.left.basis 26
def b := D.right.basis 38

def corr (x y : I × J) :=
  if D.sign x.1 x.2 = D.sign y.1 y.2 then (0:ℝ)
  else if D.sign x.1 x.2 then
    Minor.scaled (elem (D.correction (D.index x.1 x.2)) (D.index y.1 y.2)) 110
  else Minor.scaled (elem (D.correction (D.index y.1 y.2)) (D.index x.1 x.2)) 110

def model : Ends.Model I J :=
  ⟨⟨D.a,D.b,0,0,0,0,D.right.weighted 38,0,0,0,0⟩,D.left.weighted 26,Matrix.of D.corr⟩

def L : Joint I J := Matrix.of fun x y => (D.mixed x.1 x.2 y.1 y.2:ℝ) / D.unit

theorem step_entry (x y : I × J) :
    mixedStep D.a D.b x y = (D.step x.1 x.2 y.1 y.2:ℝ) / D.denominator := by
  simp only [mixedStep,matched,tensors,a,b,Side.basis,transpose_apply,of_apply,
    Matrix.add_apply,step,denominator,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  simp only [div_mul_div_comm,add_div]

variable {D} {v : Minor.ListData}

theorem Valid.p (h : D.Valid v) : Pass 26 D.left := passed h.left
theorem Valid.q (h : D.Valid v) : Pass 38 D.right := passed h.right

theorem Valid.den (h : D.Valid v) : 0 < (D.denominator:ℝ) := by
  have l := h.p.unit
  have r := h.q.unit
  unfold denominator
  positivity

theorem Valid.one (h : D.Valid v) (i : I) (j : J) (k : I) (l : J) :
    (D.mixed i j k l = atPair (D.other i l) k j ∧
    D.step i j k l = atPair (D.column k l) i j) ∧
    D.mixed i j k l * D.denominator - eval (D.mixed i j) (D.column k l) =
      if i.val = k.val ∧ j.val = l.val then D.denominator * D.unit else 0 := by
  have e := h.mixed i i.isLt
  simp only [slice,every_eq] at e
  simpa only [resolves,Bool.and_eq_true,decide_eq_true_eq] using e j j.isLt k k.isLt l l.isLt

theorem Valid.product (h : D.Valid v) (x y : I × J) :
    (D.L * mixedStep D.a D.b) x y =
      (eval (D.mixed x.1 x.2) (D.column y.1 y.2):ℝ) /
        ((D.unit:ℝ) * D.denominator) := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,step_entry,L,of_apply,as_real,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(h.one i j y.1 y.2).1.2,div_mul_div_comm]
  ring

theorem Valid.resolver (h : D.Valid v) : Resolves (mixedStep D.a D.b) D.L := by
  rw [Resolves,Matrix.mul_sub,Matrix.mul_one]
  ext ⟨i,j⟩ ⟨k,l⟩
  have z : (0:ℝ)<D.unit := by exact_mod_cast h.pos
  have d := h.den
  have test := congrArg (fun x : ℤ => (x:ℝ)) (h.one i j k l).2
  rw [Matrix.sub_apply,h.product]
  simp only [L,of_apply,Matrix.one_apply,Prod.mk.injEq]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ite,Int.cast_natCast,Int.cast_zero,Fin.val_inj] at test
  split <;> rename_i he <;> (first | rw [ite_eq_left he] at test | rw [ite_eq_right he] at test) <;>
    field_simp <;> linarith only [test]

end
end Theory.KitaevCut.Inset.Machine.Shell.Data
