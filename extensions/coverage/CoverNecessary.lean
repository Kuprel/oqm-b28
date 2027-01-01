import CoverGrowth

/-!
# Endpoint recovery forces superlinear walk lengths
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem distinct (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p < 1/2 ∧ 1/(2+rootLimit) < (191/400:ℝ) := by
  have he := Odds.positions.2.2.2.1
  have h := he.trans_le between_rates
  rw [Zoom.rate_upper hp] at h
  refine ⟨by linarith only [h],?_⟩
  have hg := Odds.positions.1
  rw [Zoom.rate,lt_div_iff₀ (by positivity)] at he
  rw [div_lt_iff₀ (by positivity)]
  linarith only [he]

theorem required (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (N K : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hK : Tendsto K atTop atTop)
    (h : Tendsto (fun j => (2-late (N j,K j))/4) atTop (𝓝 p)) :
    (∀ᶠ j in atTop, minimumLength (N j) < K j) ∧
    Tendsto (fun j => (K j:ℝ)/N j) atTop atTop := by
  have hx : ∀ᶠ j in atTop, 0 < K j ∧ (low (N j) (K j)).Nonempty := by
    filter_upwards [hK.eventually (eventually_gt_atTop 0),
      h.eventually (Iio_mem_nhds (distinct hp).1)] with j hk hj
    refine ⟨hk,?_⟩
    by_contra he
    change (2-share (K j) (right (N j) (K j)))/4 < 1/2 at hj
    rw [Odds.right,dite_eq_right he,share,Nat.cast_zero,zero_div] at hj
    norm_num at hj
  refine ⟨?_, low_diverges N K hN hx⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 1),hx] with j hn hj
  obtain ⟨i,hi⟩ := hj.2
  exact length_needed hn hj.1 hi

end
end Theory.KitaevCut.Cover
