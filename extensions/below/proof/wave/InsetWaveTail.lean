import InsetWaveWalk

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


variable (a : Rotor)
def qvec : Vector83 := fun i => (a.tail i).val
def lastVec : Vector83 := fun i => (bit (a.stop i)).val
def initVec : Vector83 := fun i => (bit (a.origin i)).val
def firstVec : Vector83 := fun i => (a.first i).val
def jump (d : Bool) : Matrix S S ℝ := Matrix.of fun i j => (bit (a.move d i j)).val
def Balanced := ∀ i < 83, a.balance i = true

theorem first_calc : firstVec a = a.jump true *ᵥ a.lastVec := by
  ext i
  unfold firstVec first
  rw [val_dbl, Guard.total_eq, ← Fin.sum_univ_eq_sum_range]
  simp only [Int.cast_sum,Finset.sum_div,Matrix.mulVec,dotProduct,jump,Matrix.of_apply,
    lastVec, val_bit, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Balanced.eqn (h : a.Balanced) : a.qvec - a.jump false *ᵥ a.qvec = a.lastVec := by
  ext i
  have ht := h i i.isLt
  rw [balance,decide_eq_true_eq,Guard.total_eq,← Fin.sum_univ_eq_sum_range] at ht
  have u := congrArg (Int.cast (R:=ℝ)) ht
  push_cast at u
  have hd : (a.unit:ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
  simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,jump,Matrix.of_apply,qvec,lastVec,val_bit]
  simp only [tail,val,div_mul_div_comm, ← Finset.sum_div]
  field_simp
  linarith

variable {a}

theorem jump_left (hl : a.left = true) (d : Bool) : a.jump d = a.v.s.trans 83 d := by
  ext i j
  simp only [jump,Matrix.of_apply,move,hl,ite_true,val_bit,Dyadic.Data.trans]
  split <;> simp

theorem jump_right (hl : a.left = false) (d : Bool) :
    a.jump d = (a.v.s.trans 83 d)ᵀ := by
  ext i j
  simp only [jump,Matrix.of_apply,move,hl,Bool.false_eq_true,ite_false,val_bit,
    Matrix.transpose_apply,Dyadic.Data.trans]
  rw [Bool.xor_comm]
  split <;> simp

theorem init_left (hl : a.left = true) : a.initVec = a.v.s.u 83 := by
  ext i
  simp [initVec,origin,hl,Dyadic.Data.u]
theorem init_right (hl : a.left = false) : a.initVec = a.v.s.v 83 := by
  ext i
  simp [initVec,origin,hl,Dyadic.Data.v]
theorem last_left (hl : a.left = true) : a.lastVec = a.v.s.v 83 := by
  ext i
  simp [lastVec,stop,hl,Dyadic.Data.v]
theorem last_right (hl : a.left = false) : a.lastVec = a.v.s.u 83 := by
  ext i
  simp [lastVec,stop,hl,Dyadic.Data.u]

variable {D : Proposal}

theorem qvec_left (hl : a.left = true) (b : a.Balanced) (h : Accepted a.v.s 83 D) :
    a.qvec = Q h (a.v.weight 83) := by
  have hz := b.eqn
  rw [jump_left hl,last_left hl] at hz
  let y := a.qvec - Q h (a.v.weight 83)
  have hzero : colOp a.v.s 83 y = 0 := by
    unfold colOp y
    rw [Matrix.mulVec_sub]
    have hh := col_eq h (a.v.weight 83)
    unfold colOp at hh
    rw [sub_sub_sub_comm,hz,hh,sub_self]
  ext i
  have z := column_bd h (y := y) (C := 0) le_rfl (by simp [hzero]) i
  simpa [y,sub_eq_zero] using z

theorem qvec_right (hl : a.left = false) (b : a.Balanced) (h : Accepted a.v.s 83 D)
    (hv : a.v.Valid 83) : a.qvec = StrictRun.P h (a.v.weight 83) := by
  have hz := b.eqn
  rw [jump_right hl,last_right hl,Matrix.mulVec_transpose] at hz
  apply (LinearMap.injective_iff_surjective.mpr (row_onto h))
  rw [row_eq,hv.head,StrictRun.row_apply,hz]

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
