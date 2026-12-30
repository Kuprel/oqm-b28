import RenewalPairTensor

/-!
# First-bit equations for representations and their responses
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Basis
open Matrix Galerkin Transfer
noncomputable section

variable {I : Type} [Fintype I]

def seed (a : Basis I) (i : I) := a.initial i ()

theorem col_empty (a : Basis I) (i : I) : a.col false i [] = a.seed i := by
  rw [col,order,ite_eq_right (by decide),run,seed]

theorem col_bit (a : Basis I) (i : I) (c : Bool) :
    tailAt c (a.col false i) = build (a.col false) (a.trans c i) := by
  funext w
  simp only [col,tailAt,order,Bool.false_eq_true,↓reduceIte,run,Matrix.mul_apply,build,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem mirror_col (a : Basis I) (i : I) : a.col true i = reflected (a.col false i) := by
  rfl

variable [DecidableEq I]

theorem start (a : Basis I) (i j : I) (left : Bool) :
    a.response left i j [] = (1 : Matrix I I ℝ) i j := by
  cases left <;> simp [response,order,advance]

theorem advance_append (a : Basis I) (v w : Word) :
    a.advance (v ++ w) = a.advance v * a.advance w := by
  induction v with
  | nil => simp [advance]
  | cons c v ih => rw [List.cons_append,advance,advance,ih,Matrix.mul_assoc]

theorem advance_bit (a : Basis I) (w : Word) (c : Bool) :
    a.advance (w ++ [c]) = a.advance w * a.trans c := by
  rw [advance_append,advance,advance,Matrix.mul_one]

theorem bit_left (a : Basis I) (i k : I) (c : Bool) :
    tailAt c (a.response true i k) = build (a.response true i) ((a.trans c)ᵀ k) := by
  funext w
  simp only [tailAt,response,order,↓reduceIte,List.reverse_cons,advance_bit,
    Matrix.mul_apply,build,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun j _ => _root_.mul_comm _ _)

theorem bit_right (a : Basis I) (j l : I) (c : Bool) :
    tailAt c (a.response false j l) =
      build (fun k => a.response false k l) (a.trans c j) := by
  funext w
  simp only [tailAt,response,order,Bool.false_eq_true,↓reduceIte,advance,Matrix.mul_apply,build,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem from_seed (a : Basis I) (i : I) : a.col true i = build (a.response true i) a.seed := by
  funext w
  have h := a.run_append (order true w) []
  rw [List.append_nil,run] at h
  simp only [col,h,Matrix.mul_apply,build,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    seed,response]
  exact Finset.sum_congr rfl (fun j _ => _root_.mul_comm _ _)

end
end Theory.KitaevCut.Renewal.Ends.Basis
