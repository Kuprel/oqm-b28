import OddsRows

/-!
# Both restoration endpoints from a single row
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

def sizes : Filter (ℕ × ℕ) := atTop.curry atTop
def early (v : ℕ × ℕ) := share v.2 (left v.1 v.2)
def late (v : ℕ × ℕ) := share v.2 (right v.1 v.2)

theorem close (ha : a < Zoom.rate rootLimit) (hx : Zoom.rate rootLimit < x)
    (hy : y < Zoom.rate lastLimit) (hb : Zoom.rate lastLimit < b) :
    ∀ᶠ v in sizes, a < early v ∧ early v < x ∧ y < late v ∧ late v < b := by
  rw [sizes,eventually_curry_iff]
  filter_upwards [outside ha hb,inside hx hy] with n hn hn'
  filter_upwards [hn,hn'] with k hk hk'
  exact located hk' hk

theorem early_limit : Tendsto early sizes (𝓝 (Zoom.rate rootLimit)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hb⟩ := exists_gt (Zoom.rate lastLimit)
    exact (close ha (lt_add_one _) (sub_one_lt _) hb).mono fun _ h => h.1
  intro b hb
  exact (close (sub_one_lt _) hb (sub_one_lt _) (lt_add_one _)).mono fun _ h => h.2.1

theorem late_limit : Tendsto late sizes (𝓝 (Zoom.rate lastLimit)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact (close (sub_one_lt _) (lt_add_one _) ha (lt_add_one _)).mono fun _ h => h.2.2.1
  intro b hb
  exact (close (sub_one_lt _) (lt_add_one _) (sub_one_lt _) hb).mono fun _ h => h.2.2.2

theorem physical (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    Tendsto (fun v => (2-late v)/4) sizes (𝓝 p) ∧
    Tendsto (fun v => (2-early v)/4) sizes (𝓝 (1/(2+rootLimit))) := by
  have hh := (late_limit.const_sub 2).div_const 4
  have hl := (early_limit.const_sub 2).div_const 4
  rw [Zoom.rate_upper hp,show (2-(2-4*p))/4 = p by ring] at hh
  have h1 := positions.1
  rw [show (2-Zoom.rate rootLimit)/4 = 1/(2+rootLimit) by
    unfold Zoom.rate; field_simp; ring] at hl
  exact ⟨hh,hl⟩

end
end Theory.KitaevCut.Odds
