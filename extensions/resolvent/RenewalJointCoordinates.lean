import RenewalReflectedMatch

/-!
# Conjugating the multiplier term by term

The outer projections delete the vacuum. The sum under the output
projection contains both the open terms and the prescribed corrections.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {u : Series} {n : ℕ} {r : ℝ}

def tile (a : Basis I) (b : Basis J) (k : PairIndex I J) (u : Series) :=
  inserted k.1 (a.col true k.2.2.1) (b.col false k.2.2.2)
    (a.col true k.2.1.1) (b.col false k.2.1.2) u

def amount (T C : Joint I J) (k : PairIndex I J) :=
  if k.1 then C k.2.1 k.2.2 else T k.2.1 k.2.2

def tiles (a : Basis I) (b : Basis J) (T C : Joint I J) (u : Series) :=
  ∑ k, amount T C k • tile a b k u

theorem tile_output (hu : Stops n u) (hr : r ≠ 0) (a : Basis I) (b : Basis J)
    (T C : Joint I J) (k : PairIndex I J) :
    coord r (((jointPart (a.col true) (b.col false) T C k).scaled r).act u) =
      amount T C k • tile a b k (coord r u) := by
  rcases k with ⟨z,x,y⟩
  cases z <;> simp only [jointPart,Part.scaled,scaled_output hu hr,branch_split hu,
    mask_open,tile,amount,inserted,middleOf,clip,↓reduceIte,Bool.false_eq_true]

theorem coord_finite (r : ℝ) (p : I → Series) : coord r (∑ i, p i) = ∑ i, coord r (p i) := by
  funext w
  simp only [coord,Finset.sum_apply,Finset.mul_sum]

theorem action_output (hu : Stops n u) (hr : r ≠ 0) (a : Basis I) (b : Basis J)
    (T C : Joint I J) :
    coord r (action r (a.col true) (b.col false) T C u) = tiles a b T C (coord r u) := by
  rw [action,coord_finite,tiles]
  exact Finset.sum_congr rfl (fun k _ => tile_output hu hr a b T C k)

theorem mult_output (hu : Stops n u) (h0 : u [] = 0) (hr : r ≠ 0) (a : Basis I)
    (b : Basis J) (T C : Joint I J) :
    coord r ((multiplier r (a.col true) (b.col false) T C).act u) =
    mask cutGate (tiles a b T C (coord r u)) := by
  rw [multiplier,act_sum,mask_cut h0,coord_mask,← action_output hu hr]
  rfl

theorem cut_sub (u : Series) : mask cutGate u = u + (-(u [])) • letter [] := by
  funext w
  cases w <;> simp [mask,cutGate,letter,empty]

theorem Fast.cut (hu : Fast u) : Fast (mask cutGate u) := by
  rw [cut_sub]
  exact hu.add (Fast.scaled margin_empty _)

theorem pair_cut {v : Series} (hu : Fast u) (hv : Fast v) :
    pair 1 (mask cutGate u) v = pair 1 u v - u [] * v [] := by
  have hs : Fast (letter []) := margin_empty
  rw [cut_sub,pair_left_add hu (hs.scaled _) hv,scale_pair,pair_letter]
  simp [coord,sub_eq_add_neg]

end
end Theory.KitaevCut.Renewal.Ends
