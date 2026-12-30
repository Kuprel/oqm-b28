import InsetWaveTail

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


open Board
variable {m : ℕ}

def mid (i : S) : Keys m := .inl (.inl i)
def slot (i : Fin 5) : Keys m := .inl (.inr i)
def grow (l d : Bool) (w : Word) : Word := if l then w ++ [d] else d::w

@[simp] theorem mid_index (i : S) : (layout m).val (mid i) = i.val := rfl
@[simp] theorem slot_index (i : Fin 5) : (layout m).val (slot i) = 83 + i.val := rfl
@[simp] theorem add_index (i : Fin m) : (layout m).val (.inr i) = 88 + i.val := rfl
@[simp] theorem order_grow (l d : Bool) (w : Word) :
    Basis.order l (grow l d w) = d :: Basis.order l w := by
  cases l <;> simp [Basis.order,grow]
theorem col_grow {I : Type} [Fintype I] (b : Basis I) (l d : Bool) (w : Word) (i : I) :
    b.col l i (grow l d w) = ∑ j, b.trans d i j * b.col l j w := by
  simp only [Basis.col,order_grow,Basis.run,Matrix.mul_apply]

variable (a : Rotor) (m : ℕ)
def E := (a.engine m).col a.left
def center (w : Word) : Vector83 := fun i => a.E m (mid i) w
def field (i : Fin 5) : Series := a.E m (slot i)

theorem E_nil (i : Keys m) : a.E m i [] = (a.start ((layout m).val i)).val := by
  unfold E Basis.col
  rw [show Basis.order a.left [] = [] by simp [Basis.order],Basis.run]
  rfl

theorem E_grow (d : Bool) (w : Word) (i : Keys m) :
    a.E m i (grow a.left d w) =
      ((∑ j : S, (a.auxStep d ((layout m).val i) j).val * a.center m w j) +
      ∑ j : Fin 5, (a.auxStep d ((layout m).val i) (83 + j.val)).val * a.field m j w) +
      ∑ j : Fin m, (a.auxStep d ((layout m).val i) (88 + j.val)).val * a.E m (.inr j) w := by
  unfold E
  rw [col_grow,Fintype.sum_sum_type,Fintype.sum_sum_type]
  rfl

theorem center_nil : a.center m [] = a.initVec := by
  ext i
  rw [center,E_nil,mid_index,start,ite_eq_left i.isLt]
  rfl

theorem center_grow (d : Bool) (w : Word) :
    a.center m (grow a.left d w) = a.r.val • (a.center m w ᵥ* a.jump d) := by
  ext i
  rw [center,E_grow,mid_index]
  simp only [auxStep, show ∀ j : S, j.val < 83 from fun j => j.isLt,
    ite_true, show ∀ j : ℕ, ¬ 83 + j < 83 by omega, show ∀ j : ℕ, ¬ 88 + j < 83 by omega,
    ite_false, val_int, Int.cast_zero, show ∀ z : ℝ, 0*z=0 by simp,Finset.sum_const_zero,add_zero,
    val_times,Pi.smul_apply,smul_eq_mul,Matrix.vecMul,dotProduct,Finset.mul_sum,jump,of_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem field_nil (i : Fin 5) : a.field m i [] = (a.start (83+i.val)).val := by
  rw [field,E_nil,slot_index]

theorem field_grow (i : Fin 5) (d : Bool) (w : Word) :
    a.field m i (grow a.left d w) =
      (∑ j : S, (a.exit d (83 + i.val) j).val * a.center m w j) +
      ∑ j : Fin 5, (a.link d (83 + i.val) (83 + j.val)).val * a.field m j w := by
  rw [field,E_grow,slot_index]
  have h (j : ℕ) : (a.link d (83 + i.val) (88+j)).val = 0 := by
    have : 88+j ≠ 83 := by omega
    simp [link,show 88+j ≠ 84 by omega,this]
  simp only [auxStep, show ¬ 83 + i.val < 83 by omega, show 83 + i.val < 88 by omega,
    show ∀ j : S, j.val < 83 from fun j => j.isLt,show ∀ j : ℕ, ¬ 83 + j < 83 by omega,
    show ∀ j : ℕ, ¬ 88 + j < 83 by omega,ite_true,ite_false,h,show ∀ z : ℝ, 0*z=0 by simp,Finset.sum_const_zero,add_zero]

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
