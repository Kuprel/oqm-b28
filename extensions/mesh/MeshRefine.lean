import MeshBounds

/-!
# Pass tests descend to all grids coarser by a factor of six
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem descend (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hm : 0 < m) (hk : 6*m ≤ k)
    (hp : PassNear k α) : PassNear m α := by
  by_contra hf
  have hk0 : 0 < k := by omega
  have h1 := fail_cell ha hm (closest_le ha.1 m) hf (about ha.2 hm)
  have h2 := pass_cell ha hk0 (closest_le ha.1 k) hp (about ha.2 hk0)
  have h3 := mul_le_mul_of_nonneg_right (show 6*(m:ℝ) ≤ k by exact_mod_cast hk)
    (Real.sqrt_nonneg (2*densityE α))
  linarith only [h1,h2,h3]

theorem overlaps (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hm : 0 < m) (hk : 6*m ≤ k)
    (hi : i ≤ m) (hj : j ≤ k) (hc : Near (sizeIndex m) α (sample m i))
    (hd : Near (sizeIndex k) α (sample k j)) (hp : PassAt k j) : PassAt m i := by
  by_contra hf
  have h1 := fail_cell ha hm hi hf hc
  have h2 := pass_cell ha (by omega) hj hp hd
  have h3 := mul_le_mul_of_nonneg_right (show 6*(m:ℝ) ≤ k by exact_mod_cast hk)
    (Real.sqrt_nonneg (2*densityE α))
  linarith only [h1,h2,h3]

theorem edge_sample (hm : 0 < m) : sample m m = 11/24 := by
  rw [sample]
  field_simp
  ring

theorem nested_cells (hm : 0 < m) (hk : 6*m ≤ k) : unionCells k ⊆ unionCells m := by
  intro α h
  have hk0 : 0 < k := by omega
  have h1 := spread hk0 h
  have h2 : widthHalf k ≤ widthHalf m := by
    unfold widthHalf
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    omega
  have h3 : 0 < widthHalf k := by unfold widthHalf; positivity
  rcases le_or_gt (11/24:ℝ) α with hl|hl
  · rcases le_or_gt α (1/2:ℝ) with hu|hu
    · exact (union_window ⟨hl,hu⟩ hm).mpr
        (descend ⟨hl,hu⟩ hm hk ((union_window ⟨hl,hu⟩ hk0).mp h))
    refine union_iff.mpr ⟨0,zeroth m,?_⟩
    rw [bin,mem_Ioc,show sample m 0 = 1/2 by simp [sample]]
    constructor <;> linarith only [h1.2,hu,h2,h3]
  · have he : (11/24:ℝ) ∈ Icc (11/24:ℝ) (1/2) := by constructor <;> norm_num
    have hx : (11/24:ℝ) ∈ unionCells k := by
      obtain ⟨j,hj,hb⟩ := union_iff.mp h
      have hs := (sample_mem hk0 (in_good.mp hj).1).1
      refine union_iff.mpr ⟨j,hj,hb.1.trans hl,by linarith only [hs,h3]⟩
    have hd := descend he hm hk ((union_window he hk0).mp hx)
    have hc : closest m (11/24) = m := by rw [← edge_sample hm,closest_at_sample hm]
    rw [PassNear,hc] at hd
    refine union_iff.mpr ⟨m,in_good.mpr ⟨le_rfl,hd⟩,?_⟩
    rw [bin,mem_Ioc,edge_sample hm]
    constructor <;> linarith only [h1.1,hl,h2,h3]

end
end Theory.KitaevPauli.Ring.Probe.Mesh
