import InsetOddStep
import InsetResponseBit
import InsetShiftedEnd

/-!
# Analysis of a finitely supported input

Taking prefix coefficients against the basis gives a recursion from
the children to their parent. Reading the vacancy recovers the input.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Matrix Galerkin Transfer
noncomputable section

variable {I : Type} [Fintype I] {v : Series} {n : ℕ}

def collect (n : ℕ) (v : Series) (w : Word) : Series →ₗ[ℝ] ℝ :=
  (along n v).comp (joinRight (letter w))

theorem collect_apply (hv : Stops n v) (w : Word) (p : Series) :
    collect n v w p = peel false p v w := by
  change along n v (p ⋆ᵣ letter w) = _
  rw [adjoint_left hv,read_letter (hv.peeling _ _)]

theorem collect_vac (hv : Stops n v) (w : Word) : collect n v w empty = v w := by
  change along n v (empty ⋆ᵣ letter w) = _
  simp [read_letter hv]

theorem collect_next (hv : Stops n v) (w : Word) (p : Series) (c : Bool) :
    collect n v w (p ⋆ᵣ letter [c]) = peel false p v (c::w) := by
  rw [← collect_apply hv]
  change along n v ((p ⋆ᵣ letter [c]) ⋆ᵣ letter w) = along n v (p ⋆ᵣ letter (c::w))
  rw [letter_cons c w,Inset.assoc]

def listen (a : Basis I) (v : Series) (i : I) := peel false (a.col true i) v

variable [DecidableEq I]

theorem listen_node (hv : Stops n v) (a : Basis I) (i : I) (w : Word) :
    listen a v i w = a.initial i () * v w +
      ∑ c : Bool, ∑ j, a.trans c i j * listen a v j (c::w) := by
  unfold listen
  rw [← collect_apply hv]
  conv_lhs => rw [← a.center_col true]
  simp only [rows,map_add,map_sum,map_smul,smul_eq_mul,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_unique,Basis.enlarged,Sum.elim_inl,Sum.elim_inr,ite_true,Basis.ports,
    of_apply,collect_vac hv,collect_next hv]

omit [DecidableEq I] in
theorem listen_read (hv : Stops n v) {a : Basis I} (h : a.Valid) (w : Word) :
    ∑ i, a.read () i * listen a v i w = v w := by
  have j := congrArg (collect n v w) (congrFun (h.read_col true) ())
  simp only [rows,map_sum,map_smul,smul_eq_mul,collect_vac hv] at j
  simpa only [collect_apply hv,listen] using j

end
end Theory.KitaevCut.Inset.Machine.Odd
