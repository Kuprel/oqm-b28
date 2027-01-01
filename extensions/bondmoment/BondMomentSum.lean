import BondMomentStrip

/-!
# A first moment determines the derivative at a root
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.BondMoment
open ReflectCut OneField Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

open Finset

def moment (u : V n) : ℝ :=
  ∑ j ∈ range n, ((n:ℝ)-1-2*j) * bond n u j

theorem telescope (n : ℕ) (w : ℕ → ℝ) :
    ∑ j ∈ range n, ((n:ℝ)-j) * (w (j+1) - w j) =
      ∑ j ∈ range (n+1), w j - ((n:ℝ)+1) * w 0 := by
  let F (j : ℕ) := ((n:ℝ)+1-j) * w j
  have e : ∀ j : ℕ, ((n:ℝ)-j) * (w (j+1) - w j) =
      (F (j+1) - F j) + w j := by
    intro j
    unfold F
    push_cast
    ring
  simp_rw [e]
  rw [sum_add_distrib,sum_range_sub F,sum_range_succ]
  unfold F
  push_cast
  ring

theorem reverse (n : ℕ) (b : ℕ → ℝ) :
    ∑ j ∈ range n, ((n:ℝ)-j) * b (n-1-j) = ∑ j ∈ range n, ((j:ℝ)+1) * b j := by
  rw [← sum_range_reflect (fun j => ((j:ℝ)+1) * b j) n]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [Nat.cast_sub (by omega : j ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

theorem value (ht : 0 < t) {u : V n} (hu : Good (D t n) u 0) :
    t * (u ⬝ᵥ (direction n *ᵥ u)) =
      ((n:ℝ)+1) * t * slope u 0 + 2 * moment u := by
  have z : t * (∑ j ∈ range n, ((n:ℝ)-j) * (slope u (j+1) - slope u j)) =
      2 * ((∑ j ∈ range n, ((n:ℝ)-j) * bond n u j) -
           (∑ j ∈ range n, ((n:ℝ)-j) * bond n u (n-1-j))) := by
    rw [← sum_sub_distrib,mul_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have h := difference ht hu (mem_range.mp hj)
    rw [mul_left_comm t,h]
    ring
  rw [telescope,reverse,← sum_sub_distrib] at z
  have h : ∑ j ∈ range n, (((n:ℝ)-j) * bond n u j - ((j:ℝ)+1) * bond n u j) =
      moment u := by
    refine sum_congr rfl fun j hj => ?_
    ring
  rw [h] at z
  rw [← total,sum_mulVec,dotProduct_sum]
  change t * (∑ j ∈ range (n+1), slope u j) = _
  linarith only [z]

end
end Theory.KitaevCut.BondMoment
