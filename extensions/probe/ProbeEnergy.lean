import ProbeCharge

/-!
# A radius of stability for the count test
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

def Near (n : ℕ) (α β : ℝ) := |α-β| * Real.sqrt ((n+3:ℕ):ℝ) ≤ 1/8

theorem near_energy (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hb : β ∈ Icc (11/24:ℝ) (1/2))
    (hz : densityE α = 0) (hn : Near n α β) : ringE β n ≤ 1/2 := by
  have ha0 : 0 < α := by linarith [ha.1]
  have hb0 : 0 < β := by linarith [hb.1]
  have h1 := ring_sqrt_le hb0.le ha0.le n
  have h2 := Theory.KitaevBlock.Surface.ring_ceiling ⟨ha0.le,ha.2⟩ hz n
  have h3 : Real.sqrt (2 * ringE α n) ≤ 10/7 * α := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [h2,sq_nonneg α]⟩
  have h4 := mul_le_mul_of_nonneg_left h3 hb0.le
  have h5 := mul_le_mul_of_nonneg_right hb.2 (by positivity : 0 ≤ 10/7 * α)
  have h6 : Real.sqrt (2 * ringE β n) ≤ 1 := by
    apply le_of_mul_le_mul_left _ ha0
    unfold Near at hn
    linarith only [h1,h4,h5,hn,ha.1]
  linarith only [(Real.sqrt_le_iff.mp h6).2]

theorem window_mem (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    α ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [ha.1],ha.2⟩

theorem near_bound (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hb : β ∈ Icc (11/24:ℝ) (1/2))
    (ht : Test n β) (hn : Near n α β) : ((n+3:ℕ):ℝ) * densityE α < 18 := by
  let N : ℝ := ((n+3:ℕ):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hb0 : 0 < β := by linarith [hb.1]
  have ha0 : 0 < α := by linarith [ha.1]
  have hv := (abs_le.mp (density_sqrt_compare (window_mem ha) (window_mem hb))).2
  rw [abs_sub_comm β α] at hv
  have h1 := mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg N)
  have h2 : Real.sqrt (2 * densityE β) * Real.sqrt N ≤ 51/10 := by
    rw [← Real.sqrt_mul' _ hN.le]
    apply Real.sqrt_le_iff.mpr
    have he : N * densityE β < 13 := ht.bound hb
    exact ⟨by norm_num,by linarith only [he]⟩
  have h3 := mul_le_mul_of_nonneg_left h2 ha0.le
  have h4 : Real.sqrt (2 * densityE α) * Real.sqrt N < 6 := by
    apply lt_of_mul_lt_mul_left _ hb0.le
    change |α-β| * Real.sqrt N ≤ 1/8 at hn
    linarith only [h1,h3,hn,hb.1,ha.2]
  rw [← Real.sqrt_mul' _ hN.le,Real.sqrt_lt' (by norm_num : (0:ℝ) < 6)] at h4
  change N * densityE α < 18
  linarith only [h4]

end
end Theory.KitaevPauli.Ring.Probe
