import RenewalFormCrossings

/-!
# A quadratic expression for each substitution against the multiplier
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

variable {I J K L A B : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable {n : ℕ} {u : Series}
variable {a : Basis I} {b : Basis J} {l : A → Substitution} {h : B → Substitution}

def swapEnds (M : Joint K J) (d z : Bool) (a : Basis I) (b : Basis J) (c : Basis K)
    (i : I) (j : J) (t : K) (p q k : Series) : Expr :=
  termAt d z p q (k ⋆ᵣ shiftLeft a c i t) (b.col false j) +
  past d z p q k (b.col false j) (shiftRight a c i t) +
  through M d z (changeSeed a c i) b t j p q k

theorem swap_value (hu : Stops n u) (M : Joint K J) (d z : Bool) (a : Basis I)
    (b : Basis J) (c : Basis K) (i : I) (j : J) (t : K) (p q k : Series) :
    evaluate n u (swapEnds M d z a b c i j t p q k) =
      subForm M z a b c i j t p q k (orient d u) (orient d u) := by
  simp only [swapEnds,map_add,term_value hu,past_value hu,through_value hu,subForm]

def onLeft (x : Realization false l b K) (a : Basis I) (k : PairIndex I J) (i : A) : Expr :=
  (l i).coeff • swapEnds x.solve false k.1 a b x.aux k.2.1.1 k.2.1.2 (x.position i)
    (a.col true k.2.2.1) (b.col false k.2.2.2) (l i).input

def onRight (y : Realization true h a L) (b : Basis J) (k : PairIndex I J) (j : B) : Expr :=
  (h j).coeff • swapEnds y.solve true k.1 b a y.aux k.2.1.2 k.2.1.1 (y.position j)
    (reflected (b.col false k.2.2.2)) (reflected (a.col true k.2.2.1)) (h j).input

theorem left_value (hu : Stops n u) (x : Realization false l b K) (a : Basis I)
    (k : PairIndex I J) (i : A) :
    evaluate n u (onLeft x a k i) = x.atLeft a u u k i := by
  rw [onLeft,map_smul,smul_eq_mul,swap_value hu]
  rfl

theorem right_value (hu : Stops n u) (y : Realization true h a L) (b : Basis J)
    (k : PairIndex I J) (j : B) :
    evaluate n u (onRight y b k j) = y.atRight b u u k j := by
  rw [onRight,map_smul,smul_eq_mul,swap_value hu]
  rfl

variable [Fintype A] [Fintype B]

def subs (x : Realization false l b K) (y : Realization true h a L) (T C : Joint I J) : Expr :=
  ∑ k, amount T C k • ((∑ i, onLeft x a k i) + (∑ j, onRight y b k j))

theorem subs_value (hu : Stops n u) (x : Realization false l b K) (y : Realization true h a L)
    (T C : Joint I J) : evaluate n u (subs x y T C) = collectPairs T C (atEnds x y u u) := by
  simp only [subs,map_sum,map_smul,map_add,smul_eq_mul,left_value hu,right_value hu,
    collectPairs,atEnds]

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
