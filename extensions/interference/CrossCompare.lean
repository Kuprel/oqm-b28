import CrossBound
import ClosureSizes

/-!
# Comparison and a test using any cofinal family of rings
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Interference
open Closure Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


theorem strictly_tighter (ha : α ∈ Icc (1/4:ℝ) (1/2)) :
    ceiling α < Closure.ceiling α := by
  let s := Real.sqrt (α^2+(1-α)^2)
  let k := α * (s - α)
  have h : s^2 = α^2+(1-α)^2 := Real.sq_sqrt (by positivity)
  have hl : 0 < α := by linarith [ha.1]
  have sk : α < s := by
    have h₁ : 0 < 1-α := by linarith [ha.2]
    have h₂ : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith [sq_pos_of_pos h₁]
  have hk : 0 < k := mul_pos hl (sub_pos.mpr sk)
  have hcost : 0 ≤ α^2-(1-3*α)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ha.2)]
  have hz : (α*(1-α))^2 = k^2 + 2*α^2*k := by
    unfold k
    linear_combination -(α^2)*h
  have hh : (cost α+k)^2 < (cost α)^2+2*(α*(1-α))^2 := by
    rw [hz]
    unfold cost
    nlinarith [sq_pos_of_pos hk,mul_nonneg hcost hk.le]
  have ht := Real.lt_sqrt_of_sq_lt hh
  unfold ceiling Closure.ceiling
  change _ < α*(3*α-s)/2
  unfold k at ht
  linarith

theorem criterion (ha : α ∈ Icc 0 (1/2:ℝ)) {D : Set ℕ}
    (unbounded : ∀ n : ℕ, ∃ N ∈ D, n ≤ N) :
    densityE α = 0 ↔
      ∀ (N : ℕ) [NeZero N], N ∈ D → 4 ≤ N → ∀ E, ground N α E → E ≤ ceiling α := by
  constructor
  · exact fun hz _ _ _ hN _ hE => optimized ha hz hN hE
  intro h
  refine le_antisymm ?_ (density_nonneg ha)
  by_contra! hpos
  obtain ⟨m,hm⟩ := exists_nat_gt ((ceiling α + 9)/densityE α)
  obtain ⟨N,hD,hn⟩ := unbounded (m+4)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ N by omega)
  have hr := (abs_le.mp (KitaevLimit.ring_error ha j)).1
  have hb := mul_le_mul_of_nonneg_right
    (show (m:ℝ) ≤ j by exact_mod_cast (show m ≤ j by omega)) hpos.le
  push_cast at hr
  linarith [h (j+3) hD (by omega) _ (ring_ground α j),(div_lt_iff₀ hpos).mp hm]

theorem one_ring (ha : α ∈ Icc 0 (1/2:ℝ)) {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    {E : ℝ} (hE : ground N α E) (h : ceiling α < E) : 0 < densityE α :=
  lt_of_le_of_ne (density_nonneg ha) (fun k => h.not_ge (optimized ha k.symm hN hE))

end
end Theory.KitaevBlock.Interference
