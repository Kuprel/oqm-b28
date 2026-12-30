import RenewalJointCoordinates

/-!
# Pairing a projected multiplier with a fixed output

The vacancy correction is kept explicitly. It need only be used on
odd inputs. Each of the remaining summands has just one pair of ends.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {a : Basis I} {b : Basis J} {u v : Series} {n : ℕ} {r : ℝ}

theorem tile_fast (ha : a.Stable) (hb : b.Stable) (hu : Stops n u) (k : PairIndex I J) :
    Fast (tile a b k u) :=
  Fast.cat (ha.margin true _) (((hu.middleOf _ _).clip _).fast.cat (hb.margin false _))

theorem tiles_fast (ha : a.Stable) (hb : b.Stable) (hu : Stops n u) (T C : Joint I J) :
    Fast (tiles a b T C u) :=
  Fast.builds (fun k => tile_fast ha hb hu k) (amount T C)

def collectPairs (T C : Joint I J) (f : PairIndex I J → ℝ) :=
  ∑ k, amount T C k * f k

theorem tile_pair (ha : a.Stable) (hb : b.Stable) (hu : Stops n u)
    (T C : Joint I J) (hv : Fast v) :
    pair 1 (tiles a b T C u) v =
    collectPairs T C (fun k => pair 1 (tile a b k u) v) := by
  rw [pair_comm,tiles,pair_sum (by norm_num) hv.finite
    (fun k => ((tile_fast ha hb hu k).scaled _).finite),collectPairs]
  exact Finset.sum_congr rfl (fun k _ => by rw [pair_scale,pair_comm v])

omit [DecidableEq I] [DecidableEq J] in
theorem tiles_at (a : Basis I) (b : Basis J) (T C : Joint I J) (u : Series) (w : Word) :
    tiles a b T C u w = collectPairs T C (fun k => tile a b k u w) := by
  simp only [tiles,collectPairs,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem multiplier_pair (ha : a.Stable) (hb : b.Stable) (hu : Stops n u) (h0 : u [] = 0)
    (hr : r ≠ 0) (T C : Joint I J) (hv : Fast (coord r v)) :
    pair r ((multiplier r (a.col true) (b.col false) T C).act u) v =
    collectPairs T C (fun k => pair 1 (tile a b k (coord r u)) (coord r v) -
      tile a b k (coord r u) [] * v []) := by
  rw [← pair_coord,mult_output hu h0 hr,pair_cut (tiles_fast ha hb (weighted_stop hu _) _ _) hv,
    tile_pair ha hb (weighted_stop hu _) T C hv,tiles_at]
  simp only [collectPairs,coord,List.length_nil,pow_zero,one_mul,_root_.mul_sub,
    Finset.sum_sub_distrib,Finset.sum_mul,_root_.mul_assoc]

end
end Theory.KitaevCut.Renewal.Ends
