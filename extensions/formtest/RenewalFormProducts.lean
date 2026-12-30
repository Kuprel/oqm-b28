import RenewalFormSubstitutions

/-!
# Linear coordinates and the product of two readings
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

abbrev Scalar := SlotColumn →₀ ℝ

def valueAt (u : Series) : Scalar →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (readSlot u)

def oneSlot (c : Option Bool) (p q : Series) : Scalar := Finsupp.single (c,p,q) 1

def times (f g : Scalar) : Expr :=
  ∑ i ∈ f.support, ∑ j ∈ g.support, (f i * g j) •
    fixedMono i.1 j.1 i.2.1 i.2.2 j.2.1 j.2.2

theorem one_slot (u : Series) (c : Option Bool) (p q : Series) :
    valueAt u (oneSlot c p q) = nearby u c p q := by
  rw [valueAt,oneSlot,Finsupp.linearCombination_single,one_smul]
  rfl

theorem root_slot (u p q : Series) : valueAt u (oneSlot none p q) = middleOf p q u [] :=
  one_slot u none p q

theorem linear_eval (u : Series) (f : Scalar) :
    valueAt u f = ∑ i ∈ f.support, f i * nearby u i.1 i.2.1 i.2.2 := by
  rw [valueAt,Finsupp.linearCombination_apply]
  rfl

theorem times_eval (n : ℕ) (u : Series) (f g : Scalar) :
    evaluate n u (times f g) = valueAt u f * valueAt u g := by
  simp only [times,map_sum,map_smul,smul_eq_mul,fixed_mono,linear_eval,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => by ring)

variable {I J : Type} [Fintype I] [Fintype J]

def vacuum (a : Basis I) (b : Basis J) (T C : Joint I J) : Scalar :=
  ∑ k : PairIndex I J,
    (amount T C k * a.col true k.2.1.1 [] * b.col false k.2.1.2 []) •
      oneSlot none (a.col true k.2.2.1) (b.col false k.2.2.2)

theorem vacuum_eval (a : Basis I) (b : Basis J) (T C : Joint I J) (u : Series) :
    valueAt u (vacuum a b T C) = collectPairs T C (tileRoot a b u) := by
  simp only [vacuum,map_sum,map_smul,smul_eq_mul,root_slot,collectPairs,tileRoot]
  exact Finset.sum_congr rfl (fun k _ => by ring)

variable {A B : Type} [Fintype A] [Fintype B]

def vacant (l : A → Substitution) (h : B → Substitution) : Scalar :=
  (∑ i, (l i).coeff • ((l i).output [] • oneSlot none (l i).input empty)) +
  (∑ j, (h j).coeff • ((h j).output [] • oneSlot none empty (reflected (h j).input)))

theorem vacant_eval (l : A → Substitution) (h : B → Substitution) (u : Series) :
    valueAt u (vacant l h) = emptyRead l h u := by
  simp only [vacant,map_add,map_sum,map_smul,smul_eq_mul,root_slot,emptyRead]
  refine congrArg₂ (· + ·) rfl ?_
  exact Finset.sum_congr rfl (fun j _ => by ring)

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
