import HitHold
import TiltError

/-!
# The exponential rate determines the thermodynamic energy density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

theorem root_error (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    |root α n - (1-2*densityE α)| ≤ (1/2) / ((n+3:ℕ):ℝ) := by
  have he := abs_le.mp (KitaevBlock.Tilt.quarter n (Ioo_subset_Icc_self ha))
  unfold root
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith only [he.1,he.2]

theorem rate_error (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    |rate α n - (1-2*densityE α)| ≤ 2*α / Real.sqrt ((n+3:ℕ):ℝ) + (7/2) / ((n+3:ℕ):ℝ) := by
  have hh : rate α n - (1-2*densityE α) =
      (rate α n - root α n) + (root α n - (1-2*densityE α)) := by ring
  rw [hh]
  apply le_trans (abs_add_le _ _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (rate_order ha n).2.1)]
  exact le_trans (add_le_add (rate_finite ha n) (root_error ha n)) (by
    rw [add_assoc,← add_div]
    norm_num)

theorem rate_limit (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (rate α) atTop (𝓝 (1-2*densityE α)) := by
  have t : Tendsto (fun n : ℕ => ((n+3:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (Real.dist_eq _ _).le.trans (rate_error ha n)) ?_
  simpa only [add_zero,Function.comp_apply] using ((tendsto_const_nhds (x := 2*α)).div_atTop
    (Real.tendsto_sqrt_atTop.comp t)).add ((tendsto_const_nhds (x := (7/2:ℝ))).div_atTop t)

theorem long_returns (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : densityE α = 0) (hy : y ∈ Ico (0:ℝ) 1) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, y^(2*k) < law α n (2*k) := by
  have ht := rate_limit ha
  rw [h,mul_zero,sub_zero] at ht
  filter_upwards [ht.eventually (lt_mem_nhds hy.2)] with n hn
  exact eventually_atTop.mpr (even_tail ha hy.1 hn)

theorem short_returns (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : 0 < densityE α) :
    ∃ y ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop, ∀ j, law α n j ≤ y^j := by
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt (by norm_num : (0:ℝ)<1)
    (show 1-2*densityE α < 1 by linarith only [h]))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hy
  refine ⟨y,⟨h1,hy'⟩,?_⟩
  filter_upwards [(rate_limit ha).eventually (gt_mem_nhds h2)] with n hn
  exact fun j => ((rate_mem ha n).2 j).trans (pow_le_pow_left₀ (rate_mem ha n).1 (le_of_lt hn) j)

end
end Theory.KitaevPauli.Ring.Hit
