import HitVisits

/-!
# The convergence radius of the weighted visits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

theorem root_strict (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : root α n < 1 := by
  unfold root
  exact sub_lt_self 1 (div_pos (mul_pos (by norm_num)
    (energy_pos (by omega) ha (ring_ground α n))) (by positivity))

theorem volume_bounds (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    root α n ^ k / 2^(n+2) ≤ volume α n k ∧ volume α n k ≤ 2 * (root α n ^ k) := by
  have h := mass_bounds ha n k
  unfold volume
  refine ⟨div_le_div_of_nonneg_right h.1 (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity)]
  apply h.2.trans
  rw [pow_succ (2:ℝ) (n+2)]
  exact le_of_eq (by ring)

theorem volume_lim (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    Tendsto (volume α n) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (root_nonneg ha n) (root_strict ha n)).const_mul 2
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => (div_nonneg (pow_nonneg (root_nonneg ha n) k) (by positivity)).trans
      (volume_bounds ha n k).1) (fun k => (volume_bounds ha n k).2)

theorem probability_lim (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    Tendsto (series α 1 n) atTop (𝓝 (1/(1-2*α)^2)) := by
  have hr : 0 < 1-2*α := by linarith [ha.2]
  have h := (tendsto_const_nhds (x := (1:ℝ)) |>.sub (volume_lim ha n)).div_const ((1-2*α)^2)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with k
  apply (div_eq_iff (by positivity : (1-2*α)^2 ≠ 0)).mpr
  linarith only [probability_sum ha n k]

theorem weighted_tail (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 1 ≤ b) (n : ℕ) (hk : k ≤ m) :
    b^k * (volume α n k - volume α n m) ≤
      (1-2*α)^2 * (series α b n m - series α b n k) := by
  induction m,hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he := volume_drop ha n m
    have hf : 0 ≤ pinned α n m := weight_nn ha n m _
    have hw := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hm)
        (mul_nonneg (sq_nonneg (1-2*α)) hf)
    rw [series_inc]
    linarith only [ih,hw,congrArg (b^k * ·) he]

theorem visits_necessary (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 1 ≤ b)
    (h : ∀ k : ℕ, series α b n k ≤ K) : b * root α n < 1 := by
  let L := ⨆ k, series α b n k
  have hL : Tendsto (series α b n) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (series_mono ha (zero_le_one.trans hb) n)
      ⟨K,by rintro _ ⟨i,rfl⟩;exact h i⟩
  by_contra! hl
  have le (k : ℕ) : 1 / (2:ℝ)^(n+2) ≤ (1-2*α)^2 * (L - series α b n k) := by
    have hw : 1 / (2:ℝ)^(n+2) ≤ b^k * volume α n k := by
      have hb' := zero_le_one.trans hb
      apply le_trans _ (mul_le_mul_of_nonneg_left (volume_bounds ha n k).1 (pow_nonneg hb' k))
      rw [← mul_div_assoc,← mul_pow]
      exact div_le_div_of_nonneg_right (one_le_pow₀ hl) (by positivity)
    have ht := ((tendsto_const_nhds (x := volume α n k)).sub (volume_lim ha n)).const_mul (b^k)
    rw [sub_zero] at ht
    exact hw.trans (le_of_tendsto_of_tendsto ht
      ((hL.sub_const (series α b n k)).const_mul ((1-2*α)^2))
      (eventually_atTop.2 ⟨k,fun _ hkm => weighted_tail ha hb n hkm⟩))
  have he := ((tendsto_const_nhds (x := L)).sub hL).const_mul ((1-2*α)^2)
  rw [sub_self,mul_zero] at he
  exact (by positivity : 0 < 1 / (2:ℝ)^(n+2)).not_ge
    (ge_of_tendsto he (Eventually.of_forall le))

end
end Theory.KitaevPauli.Ring.Hit
