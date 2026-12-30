import InsetWaveSplit

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


open Galerkin Transfer
variable {a : Rotor} {n m k : ℕ} {u : Series}

theorem left_sum (s : a.Ready) (h : a.Visible n) (hl : a.left = true) (u : Series) :
    sideSum (a.terms n m) false u =
      sideSum (leftList eps.val a.r.val (value a.v)) false u := by
  rw [all_terms,left_expand,h.ink_83,ink_84,h.ink_85,Visible.ink_86_left hl,h.ink_87,
    s.start_left m hl,s.output_left m hl,vacuum_aux,hl]
  simp only [Substitution.applyTo,Bool.false_eq_true,ite_false,ite_true,signL,Int.cast_neg,
    Int.cast_one,neg_neg,one_mul,add_zero,peel_zero,Inset.mul_zero,one_smul,empty_mul,
    peel_scale_one,Inset.add_mul,Inset.smul_mul,Inset.mul_smul,Inset.assoc]
  funext w
  simp only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem right_sum (s : a.Ready) (h : a.Visible n) (hl : a.left = false) (hu : Stops k u) :
    sideSum (a.terms n m) true u =
      sideSum (rightList eps.val a.r.val (value a.v)) true u := by
  rw [all_terms,right_expand,h.ink_83,ink_84,h.ink_85,h.ink_86_right hl,h.ink_87,
    s.start_right m hl,s.output_right m hl,s.repeat_right m hl,vacuum_aux,hl]
  simp only [Substitution.applyTo,Bool.false_eq_true,ite_false,ite_true,signL,
    Int.cast_one,one_mul,peel_zero,Inset.zero_mul,one_smul,Inset.mul_empty,
    peel_add_one hu,peel_scale_one,Inset.mul_sub,Inset.smul_mul,Inset.mul_smul,Inset.assoc]
  funext w
  simp only [Pi.add_apply,Pi.zero_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem right_all (s : a.Ready) (h : a.Visible n) (hl : a.left = false) (hu : Stops k u) :
    sideSum (a.bits n 0) true u =
      sideSum (rightList eps.val a.r.val (value a.v)) true u := by
  rw [side_decomp,right_sum s h hl hu,Fin.sum_univ_zero,add_zero]

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
