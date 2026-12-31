import OccupSector
import OccupSplit

/-!
# Distributing all nonvacuum mass over successive differences
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Occup
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def margin (u : Cube n → ℝ) (j : ℕ) :=
  sector n u (j+1) + sector n u (j+2) - 2*(charge n u j - charge n u (j+1))

theorem pairs_total (u : Cube n → ℝ) (m : ℕ) :
    (∑ k ∈ range m, margin u (2*k)) + 2*(∑ k ∈ range m, excess u k) + sector n u 0 =
    ∑ j ∈ range (2*m+1), sector n u j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,Nat.mul_succ,sum_range_succ,
      sum_range_succ (f := sector n u) (2*m+1),← ih]
    unfold margin excess
    ring

theorem exact_slope {u : Cube n → ℝ} (hu : Good (D t n) u s) (hm : n ≤ 2*m) :
    t * (u ⬝ᵥ (direction n *ᵥ u)) = s + (u (vac n))^2 +
      ∑ k ∈ range m, margin u (2*k) := by
  have h := pairs_total u m
  rw [total u (by omega),hu.unit,sector_vac,in_pairs u hm] at h
  rw [slope_value hu]
  linarith

theorem bad_pair {u : Cube n → ℝ} (ht : 0 < t) (hu : Good (D t n) u 0)
    (hd : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) (hm : n ≤ 2*m) :
    ∃ k < m, margin u (2*k) < 0 := by
  by_contra! h
  have h0 := sum_nonneg (s := range m) (f := fun k => margin u (2*k))
    (fun i hi => h i (mem_range.mp hi))
  have hv := hu.pos (site ht n).neg (site ht n).conn (vac n)
  have e := mul_nonpos_of_nonneg_of_nonpos ht.le hd
  rw [exact_slope hu hm] at e
  linarith [sq_pos_of_pos hv]

end
end Theory.KitaevCut.Occup
