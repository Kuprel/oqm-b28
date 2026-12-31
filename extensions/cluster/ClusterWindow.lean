import ClusterDecay

/-!
# Heavy terms at nearby couplings share a fixed mark range
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cluster
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ}

theorem tail_bound (ht : 0 < t) (htr : t ≤ r)
    (hs : 0 ≤ ((i:ℝ)-a*((2*k:ℕ):ℝ))*h)
    (hc : ((chosenEmpty n k).coeff i:ℝ) * (r*Real.exp h)^i ≤
      (k:ℝ)^2 * (growth n (r*Real.exp h))^(2*k)) :
    ((chosenEmpty n k).coeff i:ℝ) * t^i ≤ (k:ℝ)^2 * (price n a r h)^(2*k) := by
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htr i)
    (Nat.cast_nonneg (α:=ℝ) ((chosenEmpty n k).coeff i))
  have hz := (hm.trans (Zoom.covered (Nat.cast_nonneg _) (ht.le.trans htr) hs))
  refine hz.trans ?_
  unfold Zoom.toll price
  rw [mul_pow (Real.exp (-a*h)),mul_left_comm ((k:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem vanish (hn : 0 < n) (hw : 0 < w) (hr : 0 < r)
    (hp : price n a r h < growth n w) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc w r, ∀ i ≤ 2*k, Heavy n k i t →
      ((i:ℝ)-a*((2*k:ℕ):ℝ))*h < 0 := by
  have hz := mul_pos hr (Real.exp_pos h)
  have he : 0 < price n a r h := mul_pos (Real.exp_pos _) (growth_pos hz n)
  filter_upwards [eventually_term hz n,beats he hp] with k hk hb t ht i hi hg
  by_contra! hs
  have hu := tail_bound (hw.trans_le ht.1) ht.2 hs (hk i hi)
  have hg' := pow_le_pow_left₀ (growth_pos hw n).le (growth_mono hn hw ht.1) (2*k)
  exact hb.not_ge ((hg'.trans hg).trans (mul_le_mul_of_nonneg_left hu (by positivity)))

def Inside (k i : ℕ) (a b : ℝ) : Prop :=
  a*((2*k:ℕ):ℝ) < (i:ℝ) ∧ (i:ℝ) < b*((2*k:ℕ):ℝ)

theorem window (hr : 0 < r) (hz : bulk r = 0)
    (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) :
    ∃ w : ℝ, 0 < w ∧ w < r ∧ ∀ᶠ n in atTop,
      ∀ᶠ k in atTop, ∀ t ∈ Icc w r, ∀ i ≤ 2*k, Heavy n k i t → Inside k i a b := by
  obtain ⟨w,u,v,hw,hwr,hu,hv,hg⟩ := prepare hr hz ha hb
  refine ⟨w,hw,hwr,?_⟩
  filter_upwards [hg,eventually_gt_atTop 0] with n h hn
  filter_upwards [vanish hn hw hr h.1,vanish hn hw hr h.2] with k h1 h2 t ht i hi he
  constructor
  · exact lt_of_not_ge fun hz' => (h1 t ht i hi he).not_ge
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz') hu.le)
  exact lt_of_not_ge fun hz' => (h2 t ht i hi he).not_ge (mul_nonneg (sub_nonneg.mpr hz') hv.le)

end
end Theory.KitaevCut.Cluster
