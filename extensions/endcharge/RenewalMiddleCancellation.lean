import RenewalChargeEntry

/-!
# Cancellation by transposition

The charge on a free middle pairs opposite left parities, so the
two contributions cancel. The closed terms have no internal charge.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {a : Basis I} {b : Basis J} {u : Series} {n : ℕ} {T C : Joint I J}

def opposite (σ : I → ℝ) (T : Joint I J) :=
  ∀ x y, T x y ≠ 0 → σ x.1 + σ y.1 = 0

def sameMiddle (e : ℝ) (a : Basis I) (b : Basis J) (u : Series) (k : PairIndex I J) :=
  a.tag k.2.1.1 * insideCharge e k.1 (a.col true k.2.2.1) (b.col false k.2.2.2)
    (a.col true k.2.1.1) (b.col false k.2.1.2) u u

def exchangePair (I J : Type) : PairIndex I J ≃ PairIndex I J :=
  Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm (I × J) (I × J))

theorem opposite_terms (hu : Stops n u) (ht : Tᵀ = T) (ho : opposite a.tag T)
    (e : ℝ) (b : Basis J) (C : Joint I J) (k : PairIndex I J) :
    amount T C (exchangePair I J k) * sameMiddle e a b u (exchangePair I J k) =
    -(amount T C k * sameMiddle e a b u k) := by
  rcases k with ⟨z,x,y⟩
  change amount T C (z,y,x) * sameMiddle e a b u (z,y,x) = _
  cases z
  · have hxy : T y x = T x y := congrArg (fun M : Joint I J => M x y) ht
    simp only [sameMiddle,amount,Bool.false_eq_true,↓reduceIte,hxy]
    by_cases hz : T x y = 0
    · simp [hz]
    have he : a.tag x.1 = -a.tag y.1 := eq_neg_of_add_eq_zero_left (ho _ _ hz)
    rw [inside_swap hu e false (a.col true x.1) (b.col false x.2)
      (a.col true y.1) (b.col false y.2),he]
    ring
  · simp [sameMiddle,inside_zero]

theorem middle_cancels (hu : Stops n u) (ht : Tᵀ = T) (ho : opposite a.tag T)
    (e : ℝ) (b : Basis J) (C : Joint I J) :
    collectPairs T C (sameMiddle e a b u) = 0 := by
  have he := (exchangePair I J).sum_comp (fun k => amount T C k * sameMiddle e a b u k)
  simp only [opposite_terms hu ht ho,Finset.sum_neg_distrib] at he
  unfold collectPairs
  linarith only [he]

end
end Theory.KitaevCut.Renewal.Ends
