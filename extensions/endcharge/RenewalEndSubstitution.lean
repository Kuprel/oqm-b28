import RenewalChargeFormEnds

/-!
# One-sided terms at a fixed radius

The matching column is read from its own end. The output is written
in physical order. Each list separately specifies only one end.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

structure Substitution where
  coeff : ℝ
  input : Series
  output : Series

namespace Substitution

def applyTo (t : Substitution) (right : Bool) (u : Series) :=
  t.coeff • (if right then peel true t.input u ⋆ᵣ t.output
    else t.output ⋆ᵣ peel false t.input u)

def part (t : Substitution) (right : Bool) : Part :=
  if right then ⟨t.coeff,openGate,empty,reflected t.input,empty,t.output⟩
  else ⟨t.coeff,openGate,t.input,empty,t.output,empty⟩

def Good (t : Substitution) := Fast t.input ∧ Fast t.output

variable {t : Substitution} {n : ℕ} {u : Series} {r : ℝ}

theorem output_fast (ho : Fast t.output) (hu : Stops n u) (right : Bool) :
    Fast (t.applyTo right u) := by
  cases right
  · exact (ho.cat (hu.peeling _ _).fast).scaled _
  · exact ((hu.peeling _ _).fast.cat ho).scaled _

theorem scaled_decay (ht : t.Good) (hr : 0 < r) (right : Bool) :
    ((t.part right).scaled r).Decay r := by
  cases right
  · exact part_decay hr ht.1 margin_empty ht.2 margin_empty
  · exact part_decay hr margin_empty (margin_reverse ht.1) margin_empty ht.2

theorem part_output (hu : Stops n u) (hr : r ≠ 0) (t : Substitution) (right : Bool) :
    coord r (((t.part right).scaled r).act u) = t.applyTo right (coord r u) := by
  cases right
  · simp only [part,Bool.false_eq_true,↓reduceIte,Part.scaled,scaled_output hu hr,
      mask_open,branch_pre hu,Renewal.mul_empty,applyTo,pre]
  · simp only [part,↓reduceIte,Part.scaled,scaled_output hu hr,
      mask_open,branch_post hu,empty_mul,applyTo,post,twice]

end Substitution

variable {A B : Type} [Fintype A] [Fintype B]

def sideSum (f : A → Substitution) (right : Bool) (u : Series) : Series :=
  ∑ i, (f i).applyTo right u

def boundaryAct (l : A → Substitution) (h : B → Substitution) (u : Series) : Series :=
  sideSum l false u + sideSum h true u

def boundarySymbol (r : ℝ) (l : A → Substitution) (h : B → Substitution) :=
  operator r openGate (Sum.elim (fun i => (l i).part false) (fun j => (h j).part true))

variable {n : ℕ} {u : Series} {r : ℝ} {l : A → Substitution} {h : B → Substitution}

theorem boundary_decay (hr : 0 < r) (hl : ∀ i, (l i).Good) (hh : ∀ j, (h j).Good) :
    (boundarySymbol r l h).Decay r := by
  apply decay_list
  rintro (i|j)
  · exact Substitution.scaled_decay (hl i) hr false
  · exact Substitution.scaled_decay (hh j) hr true

theorem boundary_output (hu : Stops n u) (hr : r ≠ 0) (l : A → Substitution)
    (h : B → Substitution) :
    coord r ((boundarySymbol r l h).act u) = boundaryAct l h (coord r u) := by
  rw [boundarySymbol,act_sum,mask_open,mask_open,coord_finite,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Substitution.part_output hu hr,boundaryAct,sideSum]

end
end Theory.KitaevCut.Renewal.Ends
