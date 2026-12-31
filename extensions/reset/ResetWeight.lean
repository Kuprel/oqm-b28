import ResetCount

/-!
# Two independent real parameters from integer coefficient bounds
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Polynomial

def common (u v : Counts n) (i j : ℕ) : ℕ :=
  ∑ x, (u x).coeff i * (v x).coeff j

def cutoff (u : Counts n) := Finset.univ.sup fun x => (u x).natDegree

theorem expand (u : Counts n) (hu : cutoff u ≤ m) (s : ℝ) (x : Config n) :
    atPoint s u x = ∑ i ∈ Finset.range (m+1), ((u x).coeff i : ℝ) * s^i := by
  have hx : (u x).natDegree ≤ cutoff u :=
    Finset.le_sup (f:=fun y => (u y).natDegree) (Finset.mem_univ x)
  have hm : ((u x).map (Nat.castRingHom ℝ)).natDegree < m+1 :=
    Nat.lt_succ_of_le (natDegree_map_le.trans (hx.trans hu))
  simp only [atPoint,Survival.value,eval_eq_sum_range' hm,coeff_map,Nat.coe_castRingHom]

theorem common_eval (u v : Counts n) (hu : cutoff u ≤ m) (hv : cutoff v ≤ k) (s t : ℝ) :
    atPoint s u ⬝ᵥ atPoint t v =
      ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (k+1), (common u v i j : ℝ) * s^i * t^j := by
  unfold dotProduct
  simp_rw [expand u hu s,expand v hv t,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [common,Nat.cast_sum,Nat.cast_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem common_le {u v w y : Counts n} (h : ∀ i j, common u v i j ≤ common w y i j)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    atPoint s u ⬝ᵥ atPoint t v ≤ atPoint s w ⬝ᵥ atPoint t y := by
  rw [common_eval u v (le_max_left _ (cutoff w)) (le_max_left _ (cutoff y)),
    common_eval w y (le_max_right (cutoff u) _) (le_max_right (cutoff v) _)]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  gcongr
  exact h i j

end
end Theory.KitaevPauli.Ring.Reset
