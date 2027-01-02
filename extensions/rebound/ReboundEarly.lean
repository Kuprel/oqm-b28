import ReboundLoss

/-! A uniform early dip in the relative probability rate. -/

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

theorem near_one {x y : ℝ} (h : x < y) (k : ℕ) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ x < b^k*y := by
  have hc : ContinuousWithinAt (fun b : ℝ => b^k*y) (Iio 1) 1 := by fun_prop
  have hl : (∀ᶠ b : ℝ in 𝓝[<] 1, x < b^k*y) :=
    hc.tendsto.eventually_const_lt (by simpa using h)
  have hp : (∀ᶠ b : ℝ in 𝓝[<] 1, 0 < b) :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  have hm : (∀ᶠ b : ℝ in 𝓝[<] 1, b < 1) := self_mem_nhdsWithin
  exact (hp.and (hm.and hl)).exists

theorem early_dip (hs : 0 ≤ s) (ht : 0 ≤ t) (hb : 0 < b) (hb' : b < 1)
    (hk : 1 ≤ k) (he : stay s < b^k * (stay t - chance t n k)) :
    ∃ j, 1 ≤ j ∧ j < k ∧ dropAt s n j < b^(j+1)*dropAt t n j := by
  by_contra! h
  have hd (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ k) :
      b^k * (stay t - chance t n i) ≤ stay s - chance s n i := by
    induction i,hi using Nat.le_induction with
    | base => rw [first hs,first ht,sub_self,sub_self,mul_zero]
    | succ i hi ih =>
      have hu := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb.le hb'.le hi')
        (drop_nonneg ht n i)).trans (h i hi hi')
      unfold dropAt at hu
      linarith only [hu,ih (by omega)]
  linarith only [hd k hk le_rfl,he,chance_nonneg hs n k]

theorem early (ht : 0 < t) (hst : t < s) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ j, 1 ≤ j ∧ j < k ∧ dropAt s n j < b^(j+1)*dropAt t n j := by
  let u := 1-(t/(1+t))^2/2
  have hu : u < 1 := sub_lt_self 1 (by positivity)
  have hu0 : 0 ≤ u := by
    have hx : t/(1+t) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    unfold u
    nlinarith only [pow_lt_pow_left₀ hx (by positivity) (by decide : (2:ℕ) ≠ 0)]
  have hg := stay_lt ht.le hst
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hg) hu
  let k := j+1
  have hk : stay s < stay t - u^k := by
    linarith only [hj,pow_le_pow_of_le_one hu0 hu.le (show j ≤ k by unfold k; omega)]
  obtain ⟨b,hb,hb',hbe⟩ := near_one hk k
  refine ⟨b,hb,hb',k,?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (16*(k:ℝ)/t^2)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hw := (div_lt_iff₀ (by positivity : 0 < t^2)).mp
    (hm.trans_le (Nat.cast_le.mpr (show m ≤ n+3 by omega)))
  have hv : chance t n k ≤ u^k := half_decay ht (by omega : k ≤ 2*k) (by linarith only [hw]) le_rfl
  exact early_dip (ht.trans hst).le ht.le hb hb' (by unfold k; omega)
    (hbe.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hv _) (pow_nonneg hb.le _)))

end
end Theory.KitaevPauli.Ring.Rebound
