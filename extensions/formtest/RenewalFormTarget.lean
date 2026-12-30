import RenewalFormEvaluation

/-!
# Encoding the product of the two target symbols

The adjoint on the right accounts for the reversed order of the
two right indices in the trace.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {n : ℕ} {u : Series}

def core (a : Basis I) (b : Basis J) (P : Matrix I I ℝ) (Q : Matrix J J ℝ) : Expr :=
  ∑ j, ∑ l, ∑ k, ∑ i, (P i k * Q l j) •
    openMono (a.col true i) (b.col false j) (a.col true k) (b.col false l)

def cutMatrix (a : Basis I) (b : Basis J) (u : Series) (w : Word) :=
  Matrix.of fun i j => middleOf (a.col true i) (b.col false j) u w

theorem cut_states [DecidableEq I] [DecidableEq J] (hu : Stops n u) (a : Basis I) (b : Basis J) :
    cutMatrix a b u = states (a.side true) (b.side false) n u := by
  funext w
  ext i j
  exact middle_read hu (a.col true i) (b.col false j) w

theorem core_eval_at (a : Basis I) (b : Basis J) (P : Matrix I I ℝ) (Q : Matrix J J ℝ)
    (u : Series) (w : Word) :
    atQuad (readOpen u w) (core a b P Q).1 = box P Q (cutMatrix a b u w) := by
  simp only [core,Prod.fst_sum,Prod.smul_fst,openMono,map_sum,map_smul,at_single,smul_eq_mul,
    box,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.sum_mul,cutMatrix,of_apply,readOpen]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))))
  ring

theorem core_eval [DecidableEq I] [DecidableEq J] (hu : Stops n u) (a : Basis I) (b : Basis J)
    (P : Matrix I I ℝ) (Q : Matrix J J ℝ) :
    evaluate n u (core a b P Q) =
    nodes n (value (states (a.side true) (b.side false) n u) P Q) := by
  have he : (core a b P Q).2 = 0 := by
    simp [core,openMono,Prod.snd_sum]
  simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,core_eval_at,cut_states hu,
    he,map_zero,add_zero]
  rfl

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
