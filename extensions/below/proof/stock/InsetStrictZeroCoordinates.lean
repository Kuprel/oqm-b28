import InsetStrictZeroBounds

/-!
# Coordinates of the exact solutions used by the residual model
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.StrictRun
open Matrix Guard Machine.Dyadic
noncomputable section

variable {s : Data} {n : ℕ} {V : Proposal}

def position (h : Accepted s n V) (x : Space n) : Coord n := h.basis.equivFun x
def functional (h : Accepted s n V) (f : Column (Space n)) : Coord n := fun i => f (h.basis i)

variable (h : Accepted s n V) (e : ℝ)

theorem apply_column (f : Column (Space n)) (x : Space n) :
    f x = position h x ⬝ᵥ functional h f := by
  conv_lhs => rw [← h.basis.sum_equivFun x]
  simp only [map_sum,map_smul,smul_eq_mul,position,dotProduct,functional]

theorem transition (x : Space n) (c : Bool) :
    position h ((actual h e).T c x) = (position h x) ᵥ* s.trans n c :=
  express_apply h.basis.equivFun ((s.raw n e).T c) x

theorem start : position h (actual h e).a = s.head n e :=
  h.basis.equivFun.apply_symm_apply _

theorem end_value (x : Space n) :
    (actual h e).b x = position h x ⬝ᵥ s.v n := rfl

theorem standard_basis (i : Fin n) : position h (h.basis i) = standard n i := h.single i

theorem basis_output (i : Fin n) : (actual h e).b (h.basis i) = s.v n i := by
  rw [end_value,standard_basis,standard,Pi.basisFun_apply]
  simp [dotProduct,Pi.single_apply,ite_mul]

def P := position h (Guard.left h e)
def Q := functional h (Guard.right h e)

theorem row_eq : rowOp s n (P h e) = s.head n e := by
  have l := congrArg h.basis.equivFun (h.ends e).left
  rw [map_sub] at l
  change position h (actual h e).p - position h ((actual h e).T false (actual h e).p) =
    position h (actual h e).a at l
  rw [transition,start] at l
  exact l

theorem col_eq : colOp s n (Q h e) = s.v n := by
  ext i
  have r := LinearMap.congr_fun (h.ends e).right (h.basis i)
  rw [LinearMap.sub_apply,LinearMap.comp_apply,apply_column h (actual h e).q
    ((actual h e).T false (h.basis i)),transition,standard_basis,standard,
    Pi.basisFun_apply,Matrix.single_vecMul,one_smul,basis_output] at r
  exact r

end
end Theory.KitaevCut.Inset.Machine.StrictRun
