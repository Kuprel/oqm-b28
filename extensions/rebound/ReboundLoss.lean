import LightWalkCompare

/-! The distribution of the step at which mass is lost. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Rebound
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open LightWalk Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q α β : ℝ}

def dropAt (s : ℝ) (n k : ℕ) := chance s n k - chance s n (k+1)

theorem drop_nonneg (hs : 0 ≤ s) (n k : ℕ) : 0 ≤ dropAt s n k :=
  sub_nonneg.mpr (later hs n (Nat.le_succ k))

theorem drop_formula (hs : 0 ≤ s) (n k : ℕ) :
    dropAt s n k = s^2 * back s n k / factor s n ^ (k+1) := by
  have hf := factor_pos hs n
  rw [dropAt,chance,chance,pow_succ' _ k]
  field_simp
  linarith only [balance hs n k]

theorem first (hs : 0 ≤ s) (n : ℕ) : chance s n 1 = stay s := by
  have h : evolve (slow s) (field s) n 1 ∅ = ((n+3:ℕ):ℝ) := by
    have he (v : Site n) : hit ∅ v := by simp [hit]
    simp [evolve,stepMask,motion,LightWalk.weight,he,swapBit]
  rw [short_chance hs (by omega : 1 < n+3),correction,h,pow_one,pow_one,
    div_self (by positivity),mul_one]

theorem drop_zero (hs : 0 ≤ s) (n : ℕ) :
    dropAt s n 0 = 1 - stay s := by rw [dropAt,chance_zero,first hs]

theorem vanish (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    Tendsto (chance (parameter α) n) atTop (𝓝 0) := by
  have hl : root α n < 1 := sub_lt_self 1 (div_pos (mul_pos (by norm_num)
    (energy_pos (by omega) ha (ring_ground α n))) (by positivity))
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (root_nonneg ha n) hl).const_mul
    ((2:ℝ)^(n+3))).div_const ((2:ℝ)^(n+2))
  rw [mul_zero,zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (chance_nonneg (parameter_pos ha).le n) (fun k => ?_)
  rw [mass_eq]
  exact div_le_div_of_nonneg_right (mass_bounds ha n k).2 (by positivity)

theorem probability (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    HasSum (dropAt (parameter α) n) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (drop_nonneg (parameter_pos ha).le n) 1).mpr
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub (vanish ha n)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simp only [dropAt,Finset.sum_range_sub',chance_zero]

end
end Theory.KitaevPauli.Ring.Rebound
