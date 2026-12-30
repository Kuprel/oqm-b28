import InsetWaveEngine

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


open Galerkin

structure Ready (a : Rotor) : Prop where
  sol : ∃ D : Proposal, Accepted a.v.s 83 D
  valid : a.v.Valid 83
  closed : a.Balanced

variable {a : Rotor} (m : ℕ)

theorem forward_center (hl : a.left = true) (w : Word) :
    a.center m w = a.r.val^w.length • (a.v.s.u 83 ᵥ* path a.v w) := by
  induction w using List.reverseRecOn with
  | nil => simp [center_nil,init_left hl,path]
  | append_singleton w d ih =>
    have hh := a.center_grow m d w
    rw [hl] at hh
    rw [show w ++ [d] = grow true d w by rfl,hh,ih,jump_left hl,Matrix.smul_vecMul,
      Matrix.vecMul_vecMul,smul_smul]
    simp only [grow,ite_true,path_append,List.length_append,List.length_singleton,pow_succ]
    rw [mul_comm]

theorem reverse_center (hl : a.left = false) (w : Word) :
    a.center m w = a.r.val^w.length • (path a.v w *ᵥ a.v.s.v 83) := by
  induction w with
  | nil => simp [center_nil,init_right hl,path]
  | cons d w ih =>
    have hh := a.center_grow m d w
    rw [hl] at hh
    rw [show d::w = grow false d w by rfl,hh,ih,jump_right hl,Matrix.smul_vecMul,
      Matrix.vecMul_transpose,Matrix.mulVec_mulVec,smul_smul]
    simp only [grow,Bool.false_eq_true,ite_false,path,List.length_cons,pow_succ]
    rw [mul_comm]

theorem Ready.center_stop (h : a.Ready) (w : Word) :
    a.center m w ⬝ᵥ a.lastVec = coord a.r.val (value a.v) w := by
  obtain ⟨D,s⟩ := h.sol
  rw [coord,value_eq s h.valid]
  cases ha : a.left
  · rw [reverse_center m ha,last_right ha,smul_dotProduct,dotProduct_comm,
      Matrix.dotProduct_mulVec,smul_eq_mul]
  · rw [forward_center m ha,last_left ha,smul_dotProduct,smul_eq_mul]

theorem Ready.center_first (h : a.Ready) (hl : a.left = true) (w : Word) :
    a.center m w ⬝ᵥ a.firstVec = coord a.r.val (stripRight (value a.v)) w := by
  obtain ⟨D,s⟩ := h.sol
  rw [coord,stripRight,value_eq s h.valid,path_append,forward_center m hl,
    first_calc,jump_left hl,last_left hl,smul_dotProduct,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul,smul_eq_mul]

theorem Ready.center_back (h : a.Ready) (hl : a.left = true) (w : Word) :
    a.center m w ⬝ᵥ a.qvec = coord a.r.val (run back (value a.v)) w := by
  obtain ⟨D,s⟩ := h.sol
  rw [coord,back_eq s h.valid,forward_center m hl,qvec_left hl h.closed s,
    smul_dotProduct,smul_eq_mul]

theorem Ready.center_front (h : a.Ready) (hl : a.left = false) (w : Word) :
    a.center m w ⬝ᵥ a.qvec = coord a.r.val (leftRun (value a.v)) w := by
  obtain ⟨D,s⟩ := h.sol
  rw [coord,front_eq (v := a.v) s,reverse_center m hl,qvec_right hl h.closed s h.valid,
    smul_dotProduct,dotProduct_comm,Matrix.dotProduct_mulVec,smul_eq_mul]

theorem Ready.mass (h : a.Ready) :
    (dbl (a.v.s.tally 83)).val = value a.v [] := by
  obtain ⟨D,s⟩ := h.sol
  rw [value_eq s h.valid,path,Matrix.vecMul_one,Dyadic.Data.dot_eq,val_dbl]

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
