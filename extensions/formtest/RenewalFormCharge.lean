import RenewalFormPolynomials

/-!
# Quadratic expressions for the charge terms
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

def first (z : Bool) (p q a b : Series) : Expr :=
  if z then 0 else
    mono false (p ⋆ᵣ letter [true]) q (a ⋆ᵣ letter [false]) b +
    mono false (p ⋆ᵣ letter [false]) q (a ⋆ᵣ letter [true]) b

def last (z : Bool) (p q a b : Series) : Expr :=
  if z then 0 else mono false p (letter [true] ⋆ᵣ q) a (letter [true] ⋆ᵣ b)

def bulkTerm (e s : ℝ) (z : Bool) (p q a b : Series) : Expr :=
  mono z p q (plus e a) b +
  s • mono z p q a (grade (charge e b)) +
  (2*s) • last z p q a (grade (toggle b)) -
  (2 : ℝ) • first z p q (lowEnd (grade a)) b +
  (2 : ℝ) • mono true p q (highEnd (grade a)) (toggle b)

variable {n : ℕ} {u : Series}

theorem first_value (hu : Stops n u) (z : Bool) (p q a b : Series) :
    evaluate n u (first z p q a b) = leftBit z p q a b u u := by
  cases z <;> simp [first,leftBit,mono_value hu]

theorem last_value (hu : Stops n u) (z : Bool) (p q a b : Series) :
    evaluate n u (last z p q a b) = rightBit z p q a b u u := by
  cases z <;> simp [last,rightBit,mono_value hu]

theorem bulk_value (hu : Stops n u) (e s : ℝ) (z : Bool) (p q a b : Series) :
    evaluate n u (bulkTerm e s z p q a b) = localCharge e s z p q a b u u := by
  simp only [bulkTerm,map_add,map_sub,map_smul,smul_eq_mul,mono_value hu,first_value hu,
    last_value hu,localCharge]

variable {I J : Type} [Fintype I] [Fintype J]

def innerTerms (a : Basis I) (b : Basis J) (T C : Joint I J) (e s : ℝ) : Expr :=
  ∑ k : PairIndex I J, amount T C k •
    bulkTerm e s k.1 (a.col true k.2.2.1) (b.col false k.2.2.2)
      (a.col true k.2.1.1) (b.col false k.2.1.2)

theorem inner_value (hu : Stops n u) (a : Basis I) (b : Basis J) (T C : Joint I J) (e s : ℝ) :
    evaluate n u (innerTerms a b T C e s) = collectPairs T C (outerCharge e s a b u) := by
  simp only [innerTerms,map_sum,map_smul,smul_eq_mul,bulk_value hu,collectPairs,outerCharge]

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
