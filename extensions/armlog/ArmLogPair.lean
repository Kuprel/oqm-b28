import ArmLogPower

/-! A mixed test with a growing lower bound for the square of the charge. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmLog
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {L U : ℝ}
open ArmPair

theorem power_large (hx : 0 < x) :
    ∀ᶠ n in atTop, 3 < power n x :=
  ((tendsto_rpow_atTop hx).comp tendsto_size).eventually (eventually_gt_atTop 3)

variable (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
include hp

theorem pair (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1/2) (hk : 0 < K) :
    ∀ᶠ n in atTop, ∃ t ∈ band, ∃ u v : V n, ∃ z ∈ Ioo (power (n+1) x) (power (n+1) y),
      Coupled t z u v ∧ cone t ((power (n+1) x)^2 - 5) u ∧
      cone t ((power (n+1) x)^2 - 5) v ∧
      mix u v < -(K * Real.log (size (n+1)))*(u ⬝ᵥ (arm t n *ᵥ v)) := by
  filter_upwards [eventually_next (powers hp h hx.le hxy hy (mul_pos (by norm_num : (0:ℝ)<2) hk)),
    eventually_next (power_large hx),
    eventually_next (tendsto_size.eventually (eventually_gt_atTop 1))] with n hn hl hN
  obtain ⟨t,ht,w,z,hw,hz,hg⟩ := hn
  have ht' : 0 < t := lt_trans (by norm_num) ht.1
  have hs' : 2+t < z := by linarith [hz.1,ht.2]
  have hs : 0 < z := by linarith
  have hb : 0 < K * Real.log (size (n+1)) := mul_pos hk (Real.log_pos hN)
  have hK : (power (n+1) x)^2 - 5 ≤ z^2-(2+t)^2 := by
    have he := pow_lt_pow_left₀ hz.1 (by linarith) (by decide : 2 ≠ 0)
    have ht'' := ht.2
    nlinarith
  have hc := sections ht' hw
  obtain ⟨ha,hb'⟩ := cones ht' hs'.le hc hK
  refine ⟨t,ht,_,_,z,hz,hc,ha,hb',?_⟩
  apply (forced ht' hs hw (K:=K * Real.log (size (n+1)) * z) (by linarith only [hg])).trans_le
  rw [← neg_mul]
  exact mul_le_mul_of_nonpos_left (cut_bound hc ht' hs) (neg_nonpos.mpr hb.le)

theorem mixed (hx : 0 < x) (hy : x < 1/2) (hk : 0 < K)
    (h : ∃ᶠ n in atTop, ∀ t ∈ band, ∀ u v : V n,
      cone t ((power (n+1) x)^2 - 5) u → cone t ((power (n+1) x)^2 - 5) v →
      -(K * Real.log (size (n+1)))*(u ⬝ᵥ (arm t n *ᵥ v)) ≤ mix u v) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  obtain ⟨y,hxy,hy'⟩ := exists_between hy
  by_contra hf
  obtain ⟨n,hn,t,ht,u,v,_,_,_,hu,hv,hg⟩ := (h.and_eventually (pair hp hf hx hxy hy' hk)).exists
  exact hg.not_ge (hn t ht u v hu hv)

theorem matrices (hx : 0 < x) (hy : x < 1/2) (hk : 0 < K)
    (h : ∃ᶠ n in atTop, ∀ t ∈ band, ∃ m, ∃ X Y : Probe m n,
      witness t ((power (n+1) x)^2 - 5) (K * Real.log (size (n+1))) X Y) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply mixed hp hx hy hk
  refine h.mono fun n hn t ht u v hu hv => ?_
  obtain ⟨m,X,Y,hX⟩ := hn t ht
  exact ArmPair.checked hX hu hv

end
end Theory.KitaevCut.ArmLog
