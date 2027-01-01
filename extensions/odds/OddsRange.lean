import OddsDerivative

/-!
# A common range of radii for all large cuts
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

def target := Icc (9/100 : ℝ) (4/25)

theorem interior (hx : x ∈ target) : x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨l,r⟩ := hx
  constructor <;> linarith

theorem enclosing :
    ∀ᶠ n in atTop, density n (1/12) < 9/100 ∧ 4/25 < density n (1/4) := by
  have ha : (0:ℝ) < 1/12 := by norm_num
  have hb : (0:ℝ) < 1/4 := by norm_num
  have hab : (1:ℝ)/12 < 1/4 := by norm_num
  have h1 : Fraction.slopeBound Fraction.pressure (1/12) (1/4) (1/12) < 9/100 := by
    rw [Fraction.slopeBound,div_lt_iff₀ (mul_pos (sub_pos.mpr hab) (Fraction.positive ha))]
    linarith only [Fraction.lower ha,Fraction.upper (1/4)]
  have h2 : 4/25 < Fraction.slopeBound Fraction.pressure (1/12) (1/4) (1/4) := by
    rw [Fraction.slopeBound,lt_div_iff₀ (mul_pos (sub_pos.mpr hab) (Fraction.positive hb))]
    linarith only [Fraction.upper (1/12),Fraction.lower hb]
  filter_upwards [(Fraction.slope_limit ha hab ha).eventually (Iio_mem_nhds h1),
    (Fraction.slope_limit ha hab hb).eventually (Ioi_mem_nhds h2)] with n hl hr
  have hh := Fraction.bridges ha hab n
  exact ⟨hh.1.trans_lt hl,lt_of_lt_of_le hr hh.2⟩

theorem range_all :
    ∀ᶠ n in atTop, ∀ x ∈ target, radiusAt n x ∈ Ioo (1/12:ℝ) (1/4) := by
  filter_upwards [enclosing,eventually_gt_atTop 0] with n hh hn x hx
  obtain ⟨ht,he⟩ := radius_at hn (interior hx)
  rw [Set.mem_Ioo,← reflects hn (by norm_num) ht,← reflects hn ht (by norm_num),he]
  exact ⟨hh.1.trans_le hx.1,lt_of_le_of_lt hx.2 hh.2⟩

end
end Theory.KitaevCut.Odds
