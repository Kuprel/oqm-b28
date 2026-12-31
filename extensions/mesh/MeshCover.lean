import MeshGap

/-!
# Every point from the first zero onward lies near a passing sample
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem coordinate (hu : α ≤ 1/2) (hm : 0 < m) :
    ↑(closest m α) - (1:ℝ)/2 ≤ 24*(m:ℝ)*(1/2-α) ∧
    24*(m:ℝ)*(1/2-α) ≤ ↑(closest m α) + (1:ℝ)/2 := by
  have h0 : 0 ≤ 24*(m:ℝ)*(1/2-α)+1/2 :=
    add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (by norm_num)
  have h1 : (closest m α:ℝ) ≤ 24*(m:ℝ)*(1/2-α)+1/2 := Nat.floor_le h0
  have h2 : 24*(m:ℝ)*(1/2-α)+1/2 < (closest m α:ℝ)+1 := Nat.lt_floor_add_one _
  constructor <;> linarith only [h1,h2]

theorem sample_distance (hm : 0 < m) (j : ℕ) (α : ℝ) :
    |α-sample m j| * (48*(m:ℝ)) = |2*(24*(m:ℝ)*(1/2-α) - (j:ℝ))| := by
  rw [abs_sub_comm α,← abs_of_pos (show 0 < 48*(m:ℝ) by positivity),← abs_mul]
  congr 1
  rw [sample]
  field_simp
  ring

theorem nearby_sample (hm : 0 < m) (hu : α ≤ 1/2) (ht : closest m α ≤ extent m) :
    ∃ j ∈ good m, |α-sample m j| * (48*(m:ℝ)) ≤ (missing m:ℝ)+1 := by
  obtain ⟨j,hj,k,hk,h1,h2,h3⟩ := short_gap ht
  have hj' : (j:ℝ) ≤ closest m α := by exact_mod_cast h1
  have hk' : (closest m α:ℝ) ≤ k := by exact_mod_cast h2
  have hd : (k:ℝ) ≤ (j:ℝ) + (missing m:ℝ) + 1 := by exact_mod_cast h3
  have hz : (0:ℝ) ≤ missing m := by positivity
  obtain ⟨h4,h5⟩ := coordinate hu hm
  rcases le_total (2*(24*(m:ℝ)*(1/2-α))) ((j:ℝ)+k) with h|h
  · refine ⟨j,hj,?_⟩
    rw [sample_distance hm,abs_le]
    constructor <;> linarith only [hz,hd,hj',h4,h]
  · refine ⟨k,hk,?_⟩
    rw [sample_distance hm,abs_le]
    constructor <;> linarith only [hz,hd,hk',h5,h]

theorem return_cover (hp : FirstZero p) (hl : 11/24 ≤ p) (hm : 0 < m)
    (ha : α ∈ Icc p (1/2:ℝ)) :
    ∃ j ∈ good m, |α-sample m j| * (48*(m:ℝ)) ≤ (missing m:ℝ)+1 :=
  nearby_sample hm ha.2 (closest_before hp hl hm ha.1)

end
end Theory.KitaevPauli.Ring.Probe.Mesh
