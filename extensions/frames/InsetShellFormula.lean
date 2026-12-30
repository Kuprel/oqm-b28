import InsetShellModel

/-!
# Two orders of a pair of cuts and the mixed crossing
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevCut.Inset.Machine.Shell
open Ends Matrix Finset
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def stripe (L : Joint U V) (A : Matrix U U ℝ) (B : Matrix V V ℝ) (x y : U × V) :=
  ∑ i, ∑ j, L (i,x.2) (y.1,j) * (A x.1 i * B y.2 j)

omit [DecidableEq V] in
theorem first_sum (L : Joint U V) (B : Matrix V V ℝ) (i : U) (j : V) (x : U × V) :
    firstSolve L (fun w => B w.1 w.2) i j x = ∑ d, L x (i,d) * B j d := by
  simp [firstSolve,oneSource,mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
    mul_ite,ite_mul]

omit [DecidableEq V] in
theorem two_cuts (L : Joint U V) {A : Matrix U U ℝ} {B : Matrix V V ℝ}
    (ha : Aᵀ=A) (x y : U × V) :
    finiteGram L (fun w => A w.1 w.2) (fun w => B w.1 w.2) x y =
      stripe L A B x y + stripe L A B y x - A x.1 y.1 * B x.2 y.2 := by
  simp only [finiteGram,of_apply,dotProduct,bothSource,first_sum,Fintype.sum_prod_type,
    Matrix.one_apply,_root_.mul_sub,_root_.mul_add,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,ite_mul,mul_ite]
  simp
  unfold stripe
  simp only [Finset.mul_sum]
  congr 2
  · funext i
    apply sum_congr rfl
    intro j _
    ring
  · funext i
    apply sum_congr rfl
    intro j _
    have h : A i y.1 = A y.1 i := congrFun (congrFun ha y.1) i
    rw [h]; ring

theorem cross_sum (L : Joint U V) (A : Matrix U U ℝ) (B : Matrix V V ℝ)
    (x y : U × V) :
    finiteCross L A B x y = (∑ i, ∑ j, L (x.1,j) (i,y.2) * (A y.1 i * B x.2 j)) -
      A y.1 x.1 * B x.2 y.2 := by
  rw [finiteCross,Matrix.of_apply,Fintype.sum_prod_type]
  simp [Matrix.one_apply,Prod.mk.injEq,ite_and,mul_ite,_root_.mul_sub,Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end
end Theory.KitaevCut.Inset.Machine.Shell
