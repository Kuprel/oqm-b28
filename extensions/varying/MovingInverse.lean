import MovingRange

/-!
# Continuity of the inverse map from fractions to radii
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Moving
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

open scoped Classical

def radiusAt (n : ℕ) (x : ℝ) :=
  if h : 0 < n ∧ x ∈ Ioo (0:ℝ) 1 then Classical.choose (attain h.1 h.2) else 1

theorem radius_at (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < radiusAt n x ∧ density n (radiusAt n x) = x := by
  rw [radiusAt,dite_eq_left (show 0 < n ∧ x ∈ Ioo (0:ℝ) 1 from ⟨hn,hx⟩)]
  exact Classical.choose_spec (attain hn hx)

theorem inverse_at (hn : 0 < n) (ht : 0 < t) : radiusAt n (density n t) = t := by
  obtain ⟨hr,he⟩ := radius_at hn ⟨density_pos hn ht,density_lt ht n⟩
  exact le_antisymm (le_of_not_gt fun h => (ne_of_lt (density_increases hn ht h)) he.symm)
    (le_of_not_gt fun h => (ne_of_lt (density_increases hn hr h)) he)

theorem continuous_radius (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (radiusAt n) x := by
  obtain ⟨hr,he⟩ := radius_at hn hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha hr)
    have hb₀ := (max_lt_iff.mp hb).2
    have hbx := (density_increases hn hb₀ hb').trans_eq he
    filter_upwards [Ioo_mem_nhds hx.1 hx.2,Ioi_mem_nhds hbx] with y hy hy'
    obtain ⟨h₁,h₂⟩ := radius_at hn hy
    exact (max_lt_iff.mp hb).1.trans ((reflects hn hb₀ h₁).mp (lt_of_lt_of_eq hy' h₂.symm))
  intro a ha
  have hax : x < density n a := he.symm.trans_lt (density_increases hn hr ha)
  filter_upwards [Ioo_mem_nhds hx.1 hx.2,Iio_mem_nhds hax] with y hy hy'
  obtain ⟨h₁,h₂⟩ := radius_at hn hy
  exact (reflects hn h₁ (hr.trans ha)).mp (h₂.trans_lt hy')

end
end Theory.KitaevCut.Moving
