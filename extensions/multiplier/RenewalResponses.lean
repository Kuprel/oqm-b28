import RenewalOneProduct

/-!
# Transition responses at the two ends

A response column uses a coordinate vector as its initial state.
Propagating a matched prefix or suffix then uses the same transition
matrices as the original representation.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Basis
open Matrix Galerkin
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def advance (b : Basis I) : Word → Matrix I I ℝ
  | [] => 1
  | c :: w => b.trans c * b.advance w

def response (b : Basis I) (left : Bool) (i j : I) : Series :=
  fun w => b.advance (order left w) i j

theorem run_append (b : Basis I) (v w : Word) :
    b.run (v ++ w) = b.advance v * b.run w := by
  induction v with
  | nil => simp [advance]
  | cons c v ih => rw [List.cons_append,run,advance,ih,Matrix.mul_assoc]

theorem Stable.response_fast {b : Basis I} (h : b.Stable) (left : Bool) (i j : I) :
    Fast (b.response left i j) := by
  let a := { b with initial := Matrix.of (fun k _ => if j = k then 1 else 0) }
  have ha : a.Stable := h
  have he (w : Word) : a.run w = b.advance w * a.initial := by
    induction w with
    | nil => simp [run,advance]
    | cons l w ih =>
      rw [run,advance,ih,Matrix.mul_assoc]
  have h1 : a.col left i = b.response left i j := by
    funext w
    rw [col,he,response,Matrix.mul_apply]
    simp [a]
  exact h1 ▸ ha.margin left i

theorem left_split (b : Basis I) (i : I) (t : Word) :
    (fun w => b.col true i (w ++ t)) =
      ∑ j, b.response true i j t • b.col true j := by
  funext w
  simp only [col,response,order,↓reduceIte,List.reverse_append,run_append,
    Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem right_split (b : Basis I) (i : I) (t : Word) :
    (fun w => b.col false i (t ++ w)) =
      ∑ j, b.response false i j t • b.col false j := by
  funext w
  simp only [col,response,order,Bool.false_eq_true,↓reduceIte,run_append,
    Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem before_col (b : Basis I) (i : I) (n : ℕ) (g : Series) :
    before n g (b.col true i) = build (b.response true i) (fun j => along n g (b.col true j)) := by
  funext w
  rw [before,b.left_split,map_sum,build,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,_root_.mul_comm])

theorem after_col (b : Basis I) (i : I) (n : ℕ) (f : Series) :
    after n f (b.col false i) =
      build (b.response false i) (fun j => along n f (b.col false j)) := by
  funext w
  rw [after_value,b.right_split,map_sum,build,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,_root_.mul_comm])

end
end Theory.KitaevCut.Renewal.Ends.Basis
