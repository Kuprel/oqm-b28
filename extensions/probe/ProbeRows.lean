import ProbeRound

/-!
# A row of m + 1 integers for all couplings in the window
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

def PassNear (m : ℕ) (α : ℝ) : Prop := PassAt m (closest m α)

theorem all_rows (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hz : densityE α = 0) (hm : 0 < m) :
    PassNear m α :=
  (passAt_iff hm (closest_le ha.1 m)).mpr
    (near_pass ha (sample_mem hm (closest_le ha.1 m)) hz (about ha.2 hm))

theorem pass_bound (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hm : 0 < m) (h : PassNear m α) :
    2*(m:ℝ)^2 * densityE α < 1 := by
  have ht := near_bound ha (sample_mem hm (closest_le ha.1 m))
    ((passAt_iff hm (closest_le ha.1 m)).mp h) (about ha.2 hm)
  rw [size_eq hm] at ht
  push_cast at ht
  linarith only [ht]

theorem fail_large (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hp : 0 < densityE α) :
    ∃ k : ℕ, 0 < k ∧ ∀ m ≥ k, ¬ PassNear m α := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/densityE α)
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ)<k from (by positivity : (0:ℝ)<1/densityE α).trans hk)
  refine ⟨k,hk0,fun m hm hh => ?_⟩
  have h0 := hk0.trans_le hm
  have ht : (k:ℝ) ≤ 2*(m:ℝ)^2 := by
    exact_mod_cast (show k ≤ 2*m^2 from by
      nlinarith only [hm,show m ≤ m*m by simpa using Nat.mul_le_mul_left m h0])
  exact (pass_bound ha h0 hh).not_ge ((div_lt_iff₀ hp).mp (hk.trans_le ht)).le

theorem iff_unbounded (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    densityE α = 0 ↔ ∀ k : ℕ, ∃ m ≥ k, 0 < m ∧ PassNear m α := by
  constructor
  · intro h k
    exact ⟨k+1,Nat.le_succ k,Nat.succ_pos _,all_rows ha h (Nat.succ_pos _)⟩
  · intro h
    by_contra hn
    have hp := (density_nonneg (window_mem ha)).lt_of_ne (Ne.symm hn)
    obtain ⟨k,_,hk⟩ := fail_large ha hp
    obtain ⟨m,hm,_,hh⟩ := h k
    exact hk m hm hh

theorem iff_all (ha : α ∈ Icc (11/24:ℝ) (1/2)) :
    densityE α = 0 ↔ ∀ m : ℕ, 0 < m → PassNear m α :=
  ⟨fun h _ => all_rows ha h,fun h => (iff_unbounded ha).mpr fun k =>
    ⟨k+1,Nat.le_succ k,Nat.succ_pos _,h _ (Nat.succ_pos _)⟩⟩

theorem neighboring_failure (hm : 0 < m) (hj : j ≤ m) (h : ¬ PassAt m j)
    (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hd : |α-sample m j| ≤ 1/(48*m)) :
    0 < densityE α := by
  refine positive_ball (sample_mem hm hj) (mt (passAt_iff hm hj).mpr h) ha ?_
  rw [Near,root_size hm]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 48*m)] at hd
  linarith only [hd]

end
end Theory.KitaevPauli.Ring.Probe
