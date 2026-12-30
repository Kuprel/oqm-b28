import RenewalFormCharge

/-!
# A common expression for the two orientations
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

def orient (d : Bool) (u : Series) := if d then reflected u else u

def termAt (d z : Bool) (p q a b : Series) : Expr :=
  if d then mono z (reflected q) (reflected p) (reflected b) (reflected a)
  else mono z p q a b

def past (d z : Bool) (p q k b c : Series) : Expr :=
  if z then 0 else termAt d false (p ⋆ᵣ c) q k b - c [] • termAt d false p q k b

def reach (d z : Bool) (p q k b c : Series) : Expr :=
  if z then c [] • termAt d true p q k b else termAt d true (p ⋆ᵣ c) q k b

variable {n : ℕ} {u : Series}

theorem term_value (hu : Stops n u) (d z : Bool) (p q a b : Series) :
    evaluate n u (termAt d z p q a b) = segment z p q a b (orient d u) (orient d u) := by
  cases d
  · exact mono_value hu _ _ _ _ _
  · simp only [termAt,orient,↓reduceIte,mono_value hu]
    rw [← segment_flip hu.mirror hu.mirror,twice]

theorem past_value (hu : Stops n u) (d z : Bool) (p q k b c : Series) :
    evaluate n u (past d z p q k b c) = further z p q k b c (orient d u) (orient d u) := by
  cases z <;> simp [past,further,term_value hu]

theorem reach_value (hu : Stops n u) (d z : Bool) (p q k b c : Series) :
    evaluate n u (reach d z p q k b c) =
      centerRead z p q c (orient d u) * middleOf k b (orient d u) [] := by
  cases z <;> simp [reach,centerRead,term_value hu,segment_closed,_root_.mul_assoc]

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def through (L : Joint I J) (d z : Bool) (a : Basis I) (b : Basis J) (i : I) (j : J)
    (p q k : Series) : Expr :=
  ∑ h, ∑ l, (L-1) (h,j) (i,l) • reach d z p q k (b.col false l) (a.col true h)


theorem through_value (hu : Stops n u) (L : Joint I J) (d z : Bool)
    (a : Basis I) (b : Basis J) (i : I) (j : J) (p q k : Series) :
    evaluate n u (through L d z a b i j p q k) =
      crossRead L z a b i j p q k (orient d u) (orient d u) := by
  simp only [through,map_sum,map_smul,smul_eq_mul,reach_value hu,crossRead]

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
