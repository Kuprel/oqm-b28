import TrailEnergy

/-!
# Zero and positive density have distinct scales at a fixed length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

theorem medium (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0) :
    ∀ᶠ n in atTop, (cost α/30)^(n+3) ≤ sample α n := by
  have hr : 0 < (1-2*α)^2 := pow_pos (by linarith [ha.2]) _
  obtain ⟨m,hm⟩ := exists_nat_gt (3/2/(1-2*α)^2)
  filter_upwards [eventually_ge_atTop (m+64)] with n hn
  have hu : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (by omega : m ≤ n+3)
  have he := ((div_lt_iff₀ hr).mp (hm.trans_le hu)).le
  have hc := (cost_mem ha).1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n+3:ℕ):ℝ)^2)
  apply le_trans _ (sample_zero ha hz he)
  apply le_trans (mul_le_mul_of_nonneg_right (size_bound (N := n+3) (by omega)) (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hc]) _

theorem unit_cap (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : sample α n ≤ 1 :=
  (sample_bound ha n).trans (pow_le_one₀ (root_nonneg ha n) (root_le_one ha n))

theorem prefer (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0) (hb : 1 < b) :
    ∀ᶠ n in atTop, 1 ≤ b^((n+3)^2) * sample α n := by
  have hc : 0 < cost α/30 := div_pos (cost_mem ha).1 (by norm_num)
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 3)
  filter_upwards [medium ha hz,ht.eventually (eventually_ge_atTop (1/(cost α/30)))] with n hn he
  have h1 := (div_le_iff₀ hc).mp (show 1/(cost α /30) ≤ b^(n+3) from he)
  have h2 := pow_le_pow_left₀ zero_le_one h1 (n+3)
  rw [one_pow,mul_pow,← pow_mul,← sq] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left hn (pow_nonneg (zero_le_one.trans hb.le) _))

theorem tiny (ha : α ∈ Ioo (0:ℝ) (1/2)) (he : 0 < densityE α) (hc : 0 < c) :
    ∃ b : ℝ, 1 < b ∧ ∀ᶠ n in atTop, b^((n+3)^2) * sample α n < c^(n+3) := by
  obtain ⟨y,hy,hh⟩ := short_all ha he
  obtain ⟨b,hb,hb'⟩ := exists_between (one_lt_one_div hy.1 hy.2)
  have hp := zero_lt_one.trans hb
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hp.le hy.1.le)
    ((lt_div_iff₀ hy.1).mp hb')).comp (tendsto_add_atTop_nat 3))
  refine ⟨b,hb,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hc hy.1))] with n hn
  have h1 := pow_lt_pow_left₀ (show (b*y)^(n+3) < c*y from hn)
    (pow_nonneg (mul_nonneg hp.le hy.1.le) _) (show n+3 ≠ 0 by omega)
  rw [← pow_mul,← sq,mul_pow,mul_pow] at h1
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hy.1.le (n+3))
  rw [mul_assoc]
  refine lt_of_le_of_lt ?_ h1
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le _)
  apply le_trans (mul_le_mul_of_nonneg_right (hh n (2*halfLength n)) (pow_nonneg hy.1.le (n+3)))
  rw [← pow_add]
  exact pow_le_pow_of_le_one hy.1.le hy.2.le (by have := (half_bounds n).2; omega)

end
end Theory.KitaevPauli.Ring.Trail
