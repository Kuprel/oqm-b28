import SurfaceWitness
import Kitaev.FiniteEnergy

/-!
# Tests for zero limiting density using only the physical energies

Both the open-chain test and the periodic test apply on the full closed
parameter interval. A single size violating either allowance suffices.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevBlock.Surface
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}

open KitaevPauli Set

theorem ring_ceiling (ha : α ∈ Icc 0 (1/2 : ℝ)) (hz : densityE α = 0) (n : ℕ) :
    ringE α n ≤ α^2 := by
  linarith [(ring_bounds ha n).2,cut_ceiling ha hz n]

theorem physical (ha : α ∈ Icc 0 (1/2 : ℝ)) (hz : densityE α = 0)
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) {E : ℝ} (hE : ground N α E) : E ≤ α^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [ground_unique hE (ring_ground α m)]
  exact ring_ceiling ha hz m

theorem periodic_iff (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    densityE α = 0 ↔ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ E, ground N α E → E ≤ α^2 := by
  constructor
  · exact fun hz _ _ hN _ hE => physical ha hz hN hE
  intro h
  refine le_antisymm ?_ (density_nonneg ha)
  by_contra! hpos
  obtain ⟨m,hm⟩ := exists_nat_gt ((α^2 + 9)/densityE α)
  have hr := (abs_le.mp (KitaevLimit.ring_error ha m)).1
  push_cast at hr
  linarith [h (m+3) (by omega) _ (ring_ground α m),(div_lt_iff₀ hpos).mp hm]

theorem cut_iff (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    densityE α = 0 ↔ ∀ n : ℕ, cutE α (n+3) ≤ α^2/2 := by
  refine ⟨cut_ceiling ha,fun h => (periodic_iff ha).mpr ?_⟩
  intro N _ hN E hE
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [ground_unique hE (ring_ground α m)]
  linarith [h m,(ring_bounds ha m).2]

theorem positive_iff (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    0 < densityE α ↔ ∃ m E, ground (m+3) α E ∧ α^2 < E := by
  constructor
  · intro hpos
    by_contra! h
    apply hpos.ne'
    apply (periodic_iff ha).mpr
    intro N _ hN E hE
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact h m E hE
  · rintro ⟨m,E,hE,h⟩
    exact lt_of_le_of_ne (density_nonneg ha) (fun hz =>
      h.not_ge (physical ha hz.symm (by omega : 3 ≤ m+3) hE))

theorem restored_bound (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) {E : ℝ} (hE : ground N α E) :
    0 < E ∧ E ≤ α^2 ∧ E / N ≤ α^2 / N := by
  have h := physical (Ioo_subset_Icc_self ha) hz hN hE
  exact ⟨Ring.energy_pos (by omega) ha hE,h,div_le_div_of_nonneg_right h (by positivity)⟩

end
end Theory.KitaevBlock.Surface
