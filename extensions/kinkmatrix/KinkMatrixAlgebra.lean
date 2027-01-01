import KinkMatrixBasic

/-!
# Real quadratic values and entrywise nonnegativity
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}

def plus (A B : ZM n m) : ZM n m := fun x y => A x y + B x y
def sub (A B : ZM n m) : ZM n m := fun x y => A x y - B x y
def scale (b : ℤ) (A : ZM n m) : ZM n m := fun x y => b * A x y

theorem expand (A : ZM n m) (x : V n) (y : V m) :
    bil x A y = ∑ i, ∑ j, x i * (A i j:ℝ) * y j := by
  simp only [bil,put,mulVec,dotProduct,mat,Finset.mul_sum,mul_assoc]

theorem p_plus (A B : ZM n m) (x : V n) (y : V m) :
    bil x (plus A B) y = bil x A y + bil x B y := by
  simp only [expand,plus,Int.cast_add,mul_add,add_mul,Finset.sum_add_distrib]

theorem p_sub (A B : ZM n m) (x : V n) (y : V m) :
    bil x (sub A B) y = bil x A y - bil x B y := by
  simp only [expand,sub,Int.cast_sub,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem p_scale (s : ℤ) (A : ZM n m) (x : V n) (y : V m) :
    bil x (scale s A) y = (s:ℝ) * bil x A y := by
  simp only [expand,scale,Int.cast_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem distrib (A : ZM n m) (x y : V n) (z w : V m) (a b : ℝ) :
    bil (a • x + b • y) A (a • z + b • w) =
      a*(a*bil x A z+b*bil x A w)+b*(a*bil y A z+b*bil y A w) := by
  simp only [bil,put,mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

def nn (A : ZM n m) := every n (fun i => every m (fun j => decide (0 ≤ A i j)))

theorem bil_nn {A : ZM n m} (hn : nn A = true) {x : V n} {y : V m}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) : 0 ≤ bil x A y := by
  rw [expand]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hx i) ?_) (hy j)
  have h : 0 ≤ A i j := of_decide_eq_true (each (each hn i) j)
  exact_mod_cast h

def gram (A : ZM n m) := prod (flip A) A

theorem gram_nn (A : ZM n m) (x : V m) : 0 ≤ bil x (gram A) x := by
  rw [gram,bil,mul]
  change 0 ≤ bil x (flip A) (put A x)
  rw [turn,dotProduct]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

end
end Theory.KitaevCut.KinkMatrix
