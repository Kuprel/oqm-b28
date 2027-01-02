import ReboundEarly

/-! An arbitrarily late recovery whenever the limiting energy is zero. -/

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

theorem dominate (ha : α ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t)
    (hb : 0 < b) (hb' : b < 1)
    (h : ∀ j ≥ k, dropAt (parameter α) n j ≤ b^(j+1)*dropAt t n j) :
    ∀ l ≥ k, chance (parameter α) n l ≤ b^l := by
  intro l hl
  have hd (i : ℕ) (hi : l ≤ i) :
      chance (parameter α) n l - chance (parameter α) n i ≤ b^l * (chance t n l - chance t n i) := by
    induction i,hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have hw := (h i (hl.trans hi)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hb.le hb'.le (hi.trans (Nat.le_succ i))) (drop_nonneg ht n i))
      unfold dropAt at hw
      linarith only [hw,ih]
  have hx := (tendsto_const_nhds (x := chance (parameter α) n l)).sub (vanish ha n)
  rw [sub_zero] at hx
  apply le_of_tendsto hx
  filter_upwards [eventually_ge_atTop l] with i hi
  refine (hd i hi).trans (mul_le_of_le_one_right (pow_nonneg hb.le _) ?_)
  have hu := later ht n (Nat.zero_le l)
  rw [chance_zero] at hu
  linarith only [hu,chance_nonneg ht n i]

theorem no_domination (ha : α ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t)
    (hb : 0 < b) (hb' : b < 1) (hr : b < root α n) (k : ℕ) :
    ∃ j ≥ k, b^(j+1)*dropAt t n j < dropAt (parameter α) n j := by
  by_contra! h
  have hp := hb.trans hr
  have hu := (div_lt_one hp).mpr hr
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/2^(n+2) by positivity) hu
  let l := i+k
  have hv := dominate ha ht hb hb' h l (by unfold l; omega)
  rw [mass_eq] at hv
  have hx := (div_le_div_of_nonneg_right (mass_bounds ha n l).1
    (show (0:ℝ) ≤ 2^(n+2) by positivity)).trans hv
  have hy := (pow_le_pow_of_le_one (div_pos hb hp).le hu.le
    (show i ≤ l by unfold l; omega)).trans_lt hi
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hy
  rw [div_le_iff₀ (by positivity)] at hx
  exact hy.not_ge hx

theorem late (ha : α ∈ Ioo (0:ℝ) (1/2)) (he : densityE α = 0) (ht : 0 ≤ t)
    (hb : 0 < b) (hb' : b < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k, ∃ j ≥ k, b^(j+1)*dropAt t n j < dropAt (parameter α) n j := by
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/8) hb'
  filter_upwards [eventually_ge_atTop i] with n hn
  apply no_domination ha ht hb hb'
  by_contra! h
  have hu := pow_le_pow_left₀ (root_nonneg ha n) h (n+3)
  exact hi.not_ge ((root_window ha he n).trans
    (hu.trans (pow_le_pow_of_le_one hb.le hb'.le (by omega))))

end
end Theory.KitaevPauli.Ring.Rebound
