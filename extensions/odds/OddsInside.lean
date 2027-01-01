import OddsOutside

/-!
# Opposite comparisons approach both endpoints from within any error
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

def Inside (a b : ℝ) (n k : ℕ) :=
  (∃ i, inspected k i ∧ share k i < a ∧ nextHome n k i < initial n k i) ∧
  (∃ j, inspected k j ∧ b < share k j ∧ initial n k j < nextHome n k j)

theorem fixed_inside (hn : 0 < n) (hx : x ∈ Ioo (9/100:ℝ) (4/25))
    (hy : y ∈ Ioo (9/100:ℝ) (4/25)) (ha : x < a) (hb : b < y)
    (h : 0 < chosen n x) (g : chosen n y < 0) :
    ∀ᶠ k in atTop, Inside a b n k := by
  have hu := interior (x:=x) (Set.Ioo_subset_Icc_self hx)
  have hv := interior (x:=y) (Set.Ioo_subset_Icc_self hy)
  have hu' := approximation hu.1
  have hv' := approximation hv.1
  have hp := at_positive hn hu h tendsto_id hu'
  have hq := at_negative hn hv g tendsto_id hv'
  filter_upwards [eventually_gt_atTop 0,hp,hq,hu'.eventually (Icc_mem_nhds hx.1 hx.2),
    hv'.eventually (Icc_mem_nhds hy.1 hy.2),hu'.eventually (Iio_mem_nhds ha),
    hv'.eventually (Ioi_mem_nhds hb)] with k hk h1 h2 hl hr hx' hy'
  exact ⟨⟨indexAt x k,(inspected_iff hk).mpr hl,hx',h1⟩,
    ⟨indexAt y k,(inspected_iff hk).mpr hr,hy',h2⟩⟩

theorem witness_near (ha : Zoom.rate rootLimit < a) :
    ∃ m, firstRoot m < 1 ∧ Zoom.rate (firstRoot m) < a ∧
      Zoom.rate (firstRoot m) ∈ Ioo (9/100:ℝ) (4/25) := by
  have ht := positions.1
  have hh : Tendsto (fun n => Zoom.rate (firstRoot n)) atTop (𝓝 (Zoom.rate rootLimit)) :=
    (show ContinuousAt Zoom.rate rootLimit from
      by unfold Zoom.rate; fun_prop (disch := positivity)).tendsto.comp firstRoot_tendsto
  have hl := positions.2.2.2.1
  have hu := between_rates.trans_lt positions.2.2.2.2
  exact ((firstRoot_tendsto.eventually (Iio_mem_nhds rootLimit_mem.2)).and
    ((hh.eventually (Iio_mem_nhds ha)).and (hh.eventually (Ioo_mem_nhds hl hu)))).exists

theorem inside (ha : Zoom.rate rootLimit < a) (hb : b < Zoom.rate lastLimit) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, Inside a b n k := by
  obtain ⟨m,hm,hm',hi⟩ := witness_near ha
  have hr := positions.1.trans_le rootLimit_le_lastLimit
  have hl := positions.2.2.2.1.trans_le between_rates
  have hu := positions.2.2.2.2
  have h1 := point_limit (firstRoot_least m).1.1 tendsto_const_nhds tendsto_id
  have h2 := point_limit hr tendsto_const_nhds tendsto_id
  filter_upwards [eventually_gt_atTop m,h1.eventually (Iio_mem_nhds hm'),
    h1.eventually (Ioo_mem_nhds hi.1 hi.2),h2.eventually (Ioi_mem_nhds hb),
    h2.eventually (Ioo_mem_nhds hl hu)] with n hn hx hx' hy hy'
  have hn' := Nat.zero_lt_of_lt hn
  exact fixed_inside hn' hx' hy' hx hy (earlier hn' hn hm)
    ((same_sign hn' hr positions.2.2.1).1.mp (negative hr lastLimit_zero n))

end
end Theory.KitaevCut.Odds
