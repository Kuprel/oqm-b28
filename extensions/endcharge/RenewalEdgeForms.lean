import RenewalEndRealization

/-!
# Summing the two lists and retaining the empty coefficient

The terms required for the projection are linear combinations of
ordinary cut coordinates.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]
variable {l : A → Substitution} {h : B → Substitution} {u v : Series} {n : ℕ}

theorem Fast.finite_sum {f : A → Series} (hf : ∀ i, Fast (f i)) : Fast (∑ i, f i) := by
  simpa [build] using Fast.builds hf (fun _ => 1)

theorem side_fast (hl : ∀ i, (l i).Good) (hu : Stops n u) (d : Bool) :
    Fast (sideSum l d u) :=
  Fast.finite_sum (fun i => Substitution.output_fast (hl i).2 hu d)

theorem boundary_fast (hl : ∀ i, (l i).Good) (hh : ∀ j, (h j).Good) (hu : Stops n u) :
    Fast (boundaryAct l h u) := (side_fast hl hu false).add (side_fast hh hu true)

def emptyRead (l : A → Substitution) (h : B → Substitution) (u : Series) :=
  (∑ i, (l i).coeff * ((l i).output [] * middleOf (l i).input empty u [])) +
  (∑ j, (h j).coeff * (middleOf empty (reflected (h j).input) u [] * (h j).output []))

theorem peel_unit (hu : Stops n u) : peel false empty u = u := by
  rw [← middle_empty hu,middle_unit hu]

theorem right_empty (hu : Stops n u) (k : Series) :
    middleOf empty (reflected k) u = peel true k u := by
  rw [middleOf,twice,peel_unit hu]

theorem boundary_empty (hu : Stops n u) (l : A → Substitution) (h : B → Substitution) :
    boundaryAct l h u [] = emptyRead l h u := by
  simp only [boundaryAct,sideSum,Pi.add_apply,Finset.sum_apply,Substitution.applyTo,
    Pi.smul_apply,smul_eq_mul,↓reduceIte,Bool.false_eq_true,mul_nil,emptyRead,
    middle_empty hu,right_empty hu]

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable {a : Basis I} {b : Basis J}

def atEnds (x : Realization false l b K) (y : Realization true h a L)
    (u v : Series) (k : PairIndex I J) :=
  (∑ i, x.atLeft a u v k i) + (∑ j, y.atRight b u v k j)

theorem boundary_pair (x : Realization false l b K) (y : Realization true h a L)
    (ha : a.Stable) (hb : b.Stable) (hu : Stops n u) (hv : Stops n v) (k : PairIndex I J) :
    pair 1 (tile a b k u) (boundaryAct l h v) = atEnds x y u v k := by
  have hf := (tile_fast ha hb hu k).finite
  rw [boundaryAct,pair_add hf (side_fast x.good hv false).finite
    (side_fast y.good hv true).finite,sideSum,sideSum,
    pair_sum (by norm_num) hf (fun i => (Substitution.output_fast (x.good i).2 hv false).finite),
    pair_sum (by norm_num) hf (fun j => (Substitution.output_fast (y.good j).2 hv true).finite)]
  simp only [atEnds,x.left_pair ha hb hu hv,y.right_pair ha hb hu hv]

end
end Theory.KitaevCut.Renewal.Ends
