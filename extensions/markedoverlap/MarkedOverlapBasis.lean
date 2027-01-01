import BondMomentTest

/-!
# The occupied branch and the following spin
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.MarkedOverlap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}
open BondMoment

noncomputable def mark : (n : ℕ) → V n → ℕ → ℝ
  | 0, _, _ => 0
  | _+1, x, 0 => Kink.edge (hi x) (hi x)
  | n+1, x, i+1 => mark n (lo x) i - mark n (hi x) i

noncomputable def keep : (n : ℕ) → V n → ℕ → V n
  | 0, _, _ => 0
  | _+1, x, 0 => Sum.elim 0 (hi x)
  | n+1, x, i+1 => Sum.elim (keep n (lo x) i) (keep n (hi x) i)

theorem split_slope (x : V (n+1)) (j : ℕ) :
    BondMoment.slope x (j+1) = BondMoment.slope (lo x) j - BondMoment.slope (hi x) j := by
  unfold BondMoment.slope
  have e (y z : V (n+1)) : y ⬝ᵥ z = lo y ⬝ᵥ lo z + hi y ⬝ᵥ hi z := dot_sum y z
  rw [e,MirrorSite.spin_lo,MirrorSite.spin_hi,dotProduct_neg,sub_eq_add_neg]

theorem on_branch (h : i < n) (u : V n) :
    mark n u i = -BondMoment.slope (keep n u i) (i+1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [mark,split_slope]
      change _ = -(BondMoment.slope (0 : V n) 0 - BondMoment.slope (hi u) 0)
      simp only [BondMoment.slope,OneField.first,zero_dotProduct,zero_sub,neg_neg,Kink.edge]
    | succ i =>
      rw [mark,split_slope,ih (by omega),ih (by omega)]
      change _ = -(BondMoment.slope (keep n (lo u) i) (i+1) - BondMoment.slope (keep n (hi u) i) (i+1))
      ring

def totalMark (u : V n) := ∑ i ∈ Finset.range n, mark n u i

theorem total_succ (x : V (n+1)) :
    totalMark x = Kink.edge (hi x) (hi x) + totalMark (lo x) - totalMark (hi x) := by
  rw [totalMark,Finset.sum_range_succ',mark]
  simp only [mark,Finset.sum_sub_distrib,totalMark]
  ring

theorem decompose (u : V n) : base u u = BondMoment.slope u n + 2 * totalMark u := by
  induction n with
  | zero => simp [base_zero,BondMoment.slope,OneField.first,T,Kink.scalar,totalMark]
  | succ n ih =>
    rw [base_more,total_succ,split_slope]
    change base (lo u) (lo u) + pin (hi u) (hi u) = _
    rw [pin,ih,ih]
    ring

theorem value (ht : 0 < t) (hu : Good (D t n) u 0) :
    t * (u ⬝ᵥ (direction n *ᵥ u)) = BondMoment.slope u 0 + 2 * totalMark u := by
  rw [Kink.root ht hu,← Kink.split,decompose]
  exact congrArg (· + 2 * totalMark u) (MirrorSite.pair (Nat.zero_le n) ht hu).symm

end
end Theory.KitaevCut.MarkedOverlap
