import MarkedOverlapJump

/-!
# Centering the expansion at an arbitrary site
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.MarkedOverlap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}
open BondMoment


theorem expand_skip (h : i < n) (x : V n) :
    x ⬝ᵥ (skip n i *ᵥ x) = BondMoment.slope x (i+1) + 2 * mark n x i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have e (y z : V (n+1)) : y ⬝ᵥ z = lo y ⬝ᵥ lo z + hi y ⬝ᵥ hi z := dot_sum y z
    cases i with
    | zero =>
      rw [e,skip_start_lo,skip_start_hi,split_slope,mark]
      simp only [BondMoment.slope,OneField.first,Kink.edge]
      ring
    | succ i =>
      have hi : i < n := by omega
      rw [e,skip_lo,skip_hi,dotProduct_neg,split_slope,mark,ih hi,ih hi]
      ring

theorem exchange (h : i < n) (ht : 0 < t) (hu : Good (D t n) u s) :
    BondMoment.slope u (i+1) + 2 * mark n u i =
      BondMoment.slope u i + 2 * mark n u (n-1-i) := by
  have hb : n-1-i < n := by omega
  have e := ReflectCut.iso u (skip n i *ᵥ u)
  rw [reflect_skip h,ReflectCut.fixed ht hu,expand_skip hb,expand_skip h] at e
  have z : BondMoment.slope u (n-1-i+1) = BondMoment.slope u i := by
    rw [show n-1-i+1 = n-i by omega]
    exact (MirrorSite.pair h.le ht hu).symm
  rw [z] at e
  exact e.symm

def front (u : V n) (j : ℕ) := ∑ i ∈ Finset.range j, mark n u i

theorem front_step (u : V n) (j : ℕ) : front u (j+1) = front u j + mark n u j :=
  Finset.sum_range_succ _ _

theorem center (hj : j ≤ n) (ht : 0 < t) (hu : Good (D t n) u 0) :
    t * (u ⬝ᵥ (direction n *ᵥ u)) =
      BondMoment.slope u j + 2 * front u j + 2 * front u (n-j) := by
  induction j with
  | zero =>
    rw [value ht hu]
    simp [front,totalMark]
  | succ j ih =>
    have e := exchange (show j < n by omega) ht hu
    have f := front_step u (n-1-j)
    rw [show n-1-j+1 = n-j by omega] at f
    rw [ih (by omega),front_step,f,show n-(j+1) = n-1-j by omega]
    linarith only [e]

theorem midpoint (hn : 2*m = n) (ht : 0 < t) (hu : Good (D t n) u 0) :
    t * (u ⬝ᵥ (direction n *ᵥ u)) =
      BondMoment.slope u m + 4 * front u m := by
  rw [center (show m ≤ n by omega) ht hu,show n-m = m by omega]
  ring

theorem off_midpoint (hn : 2*m+1 = n) (ht : 0 < t) (hu : Good (D t n) u 0) :
    t * (u ⬝ᵥ (direction n *ᵥ u)) =
      BondMoment.slope u m + 4 * front u m + 2 * mark n u m := by
  rw [center (show m ≤ n by omega) ht hu,show n-m = m+1 by omega,front_step]
  ring

end
end Theory.KitaevCut.MarkedOverlap
