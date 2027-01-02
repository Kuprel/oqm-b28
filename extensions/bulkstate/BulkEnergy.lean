import BulkShift

/-! The energy of one interaction under the invariant state is exactly twice the periodic density. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
theorem band_read (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2))
    {w : ℕ} (hw : n+2 ≤ w) :
    reading α (band n α) w ≤ 2*densityE α + (2*Real.sqrt 2*α)/((w:ℝ)+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hw
  have b := (finite α (n+2+d)).mono (sum_band n d α)
  rw [map_sum,finite_ground] at b
  rw [reading_move,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  have c := (cut_bounds ha (by omega : n+2+d+1 ≠ 0)).1
  push_cast at b c ⊢
  linarith only [b,c,sq_nonneg α]

theorem band_upper (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    mean α (band n α) ≤ 2*densityE α := by
  have h := le_of_tendsto_of_tendsto (towards_mean α (band n α))
    ((tendsto_const_nhds (x := 2*densityE α)).add (small_ratio (2*Real.sqrt 2*α)))
    ((large (n+2)).mono fun _ hw => band_read n ha hw)
  rwa [add_zero] at h

theorem band_fixed (α : ℝ) (n : ℕ) :
    mean α (band n α) = mean α (band 0 α) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← band_back,mean_back,ih]

theorem open_sum (n : ℕ) (α : ℝ) :
    mean α (lineSq (n+1) α) = mean α (lineSq 1 α) + n * mean α (band 0 α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step,map_add,mean_front,band_fixed α n,ih,Nat.cast_succ]
    ring

theorem interaction (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    mean α (band n α) = 2*densityE α := by
  rw [band_fixed]
  refine le_antisymm (band_upper 0 ha) ?_
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_gt
    ((mean α (lineSq 1 α) + α^2) / (2*densityE α - mean α (band 0 α)))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hm
  have c := (cut_bounds ha (by omega : m+1+1 ≠ 0)).2
  have b : mean α ((2*cutE α (m+1+1)) • (1 : Register (m+1+1))) ≤
      mean α (lineSq (m+1) α) := mean_mono α (block_floor (m+1) α)
  rw [map_smul,smul_eq_mul,mean_one,open_sum] at b
  push_cast at b c
  linarith only [hm,b,c,density_nonneg ha]

theorem open_value (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    mean α (lineSq (n+1) α) = mean α (lineSq 1 α) + 2*n*densityE α := by
  rw [open_sum,interaction 0 ha]
  ring

end
end Theory.KitaevBlock.Bulk
