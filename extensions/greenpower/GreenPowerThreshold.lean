import GreenPowerMass
import Kitaev.SpinEstimate

/-!
# A zero-density test with linearly many inverse steps
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenPower
open UnsolvedTargets Single GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

def Pass (n : ℕ) (a : ℝ) : Prop := 1 ≤ score n (n+3) a

theorem finite_upper (ha : a ∈ Ioo (0:ℝ) (1/2)) {r : ℝ} (hr : 0 < r)
    (h : 2^(n+3) ≤ r^k) (hs : 1 ≤ score n k a) (hk : 0 < k) : ringE a n ≤ r := by
  have hp := energy_pos (by omega) ha (ring_ground a n)
  have h1 := le_mul_of_one_le_right (pow_nonneg hp.le k) hs
  by_contra! h2
  exact (pow_lt_pow_left₀ h2 hr.le hk.ne').not_ge
    (h1.trans ((score_bounds ha n k).2.trans h))

theorem pass_bound (ha : a ∈ Ioo (0:ℝ) (1/2)) (h : Pass n a) : ringE a n ≤ 2 :=
  finite_upper ha (by norm_num) le_rfl h (by omega)

theorem large_score (ha : a ∈ Ioo (0:ℝ) (1/2)) (hz : densityE a = 0) (n k : ℕ) :
    (4/3:ℝ)^k ≤ score n k a := by
  have he := (abs_le.mp (Theory.KitaevPauli.ring_error (Ioo_subset_Icc_self ha) n)).2
  rw [hz,mul_zero,sub_zero] at he
  have ht : Real.sqrt 2 ≤ 3/2 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hw := mul_le_mul ht ha.2.le ha.1.le (by norm_num : (0:ℝ) ≤ 3/2)
  have hp := energy_pos (by omega) ha (ring_ground a n)
  apply le_of_mul_le_mul_left _ (pow_pos hp k)
  refine le_trans ?_ (score_bounds ha n k).1
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (by linarith only [he,hw])

theorem pass_of_zero (ha : a ∈ Ioo (0:ℝ) (1/2)) (hz : densityE a = 0) (n : ℕ) :
    Pass n a :=
  (one_le_pow₀ (show (1:ℝ) ≤ 4/3 by norm_num)).trans (large_score ha hz n _)

theorem zero_of_often (ha : a ∈ Ioo (0:ℝ) (1/2))
    (h : ∀ m : ℕ, ∃ n ≥ m, Pass n a) : densityE a = 0 := by
  have hc := Ioo_subset_Icc_self ha
  by_contra hn
  have hd := lt_of_le_of_ne (density_nonneg hc) (Ne.symm hn)
  obtain ⟨m,hm⟩ := exists_nat_gt (11/densityE a)
  obtain ⟨n,hmn,ht⟩ := h m
  have hle : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hmn.trans (by omega : n ≤ n+3)
  have hi := (div_lt_iff₀ hd).mp (hm.trans_le hle)
  linarith only [hi,(abs_le.mp (KitaevLimit.ring_error hc n)).1,pass_bound ha ht]

theorem zero_iff_all (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    densityE a = 0 ↔ ∀ n, Pass n a :=
  ⟨pass_of_zero ha,fun h => zero_of_often ha fun m => ⟨m,le_rfl,h m⟩⟩

end
end Theory.KitaevPauli.Ring.GreenPower
