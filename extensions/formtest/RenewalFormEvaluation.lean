import RenewalFormSelection

/-!
# The full expression on one parity

This expression is obtained from the list of substitutions, represented
columns and coefficient matrices, independently of the word cutoff.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

variable {I J K L A B : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype A] [Fintype B] {l : A → Substitution} {h : B → Substitution}
variable {a : Basis I} {b : Basis J} {n : ℕ} {u : Series}

def output (a : Basis I) (b : Basis J) (T C : Joint I J) (w : Word) : Scalar :=
  if cutGate w then ∑ k, amount T C k • atTile a b k w else 0

def squares (a : Basis I) (b : Basis J) (T C : Joint I J) (S : Finset Word) : Expr :=
  ∑ w ∈ S, times (output a b T C w) (output a b T C w)

theorem output_eval (u : Series) (a : Basis I) (b : Basis J) (T C : Joint I J) (w : Word) :
    valueAt u (output a b T C w) = nearOutput a b T C (nearby u) w := by
  by_cases hw : cutGate w <;> simp [output,nearOutput,hw,tile_eval,collectPairs]

theorem squares_eval (n : ℕ) (u : Series) (a : Basis I) (b : Basis J)
    (T C : Joint I J) (S : Finset Word) :
    evaluate n u (squares a b T C S) = nearSquares a b T C S (nearby u) := by
  simp only [squares,map_sum,times_eval,output_eval,nearSquares,sq]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

def expanded (x : Realization false l b K) (y : Realization true h a L)
    (T C : Joint I J) (e s : ℝ) (S : Finset Word) : Expr :=
  innerTerms a b T C e s + (subs x y T C - times (vacuum a b T C) (vacant l h)) +
    squares a b T C S

theorem expanded_eval (hu : Stops n u) (x : Realization false l b K)
    (y : Realization true h a L) (T C : Joint I J) (e s : ℝ) (S : Finset Word) :
    evaluate n u (expanded x y T C e s S) =
    fullValue x y T C e s u + nearSquares a b T C S (nearby u) := by
  simp only [expanded,map_add,map_sub,inner_value hu,subs_value hu,times_eval,
    vacuum_eval,vacant_eval,squares_eval,fullValue,edgeValue]

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
