import OddsRates

/-!
# Turning strict signs into integer inequalities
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

variable {S : Set ℝ} {I : ℕ → ℕ}

theorem pass (hp : 0 < nextHome n k i) :
    initial n k i < nextHome n k i ↔ quotient n k i < 1 := by
  rw [quotient,div_lt_iff₀ (Nat.cast_pos.mpr hp),one_mul,Nat.cast_lt]

theorem fail (hp : 0 < nextHome n k i) :
    nextHome n k i < initial n k i ↔ 1 < quotient n k i := by
  rw [quotient,lt_div_iff₀ (Nat.cast_pos.mpr hp),one_mul,Nat.cast_lt]

theorem at_negative (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) (hs : chosen n x < 0)
    (hL : Tendsto L atTop atTop) (hi : Tendsto (fun k => share (L k) (I k)) atTop (𝓝 x)) :
    ∀ᶠ k in atTop, initial n (L k) (I k) < nextHome n (L k) (I k) := by
  obtain ⟨hp,h⟩ := converges hn hx hL hi
  have ha : 1 + chosen n x < 1 := by linarith
  filter_upwards [hp,h.eventually (Iio_mem_nhds ha)] with k hk hk'
  exact (pass hk).mpr hk'

theorem at_positive (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) (hs : 0 < chosen n x)
    (hL : Tendsto L atTop atTop) (hi : Tendsto (fun k => share (L k) (I k)) atTop (𝓝 x)) :
    ∀ᶠ k in atTop, nextHome n (L k) (I k) < initial n (L k) (I k) := by
  obtain ⟨hp,h⟩ := converges hn hx hL hi
  have ha : 1 < 1 + chosen n x := by linarith
  filter_upwards [hp,h.eventually (Ioi_mem_nhds ha)] with k hk hk'
  exact (fail hk).mpr hk'

theorem compact (hc : IsCompact S) (F : ℕ → ℕ → Prop)
    (h : ∀ x ∈ S, ∀ L I : ℕ → ℕ, Tendsto L atTop atTop →
       Tendsto (fun k => share (L k) (I k)) atTop (𝓝 x) → ∀ᶠ k in atTop, F (L k) (I k)) :
    ∀ᶠ k in atTop, ∀ i, share k i ∈ S → F k i := by
  have h₀ : (∀ j, ∃ k ≥ j, ∃ i, share k i ∈ S ∧ ¬ F k i) → False := by
    intro H
    choose L hL I hI hf using H
    obtain ⟨x,hx,φ,hφ,hi⟩ := hc.tendsto_subseq hI
    have hL' : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_id
    obtain ⟨k,hk⟩ := (h x hx (L ∘ φ) (I ∘ φ) (hL'.comp hφ.tendsto_atTop) hi).exists
    exact hf (φ k) hk
  apply eventually_atTop.mpr
  by_contra! bad
  exact h₀ bad

def indexAt (x : ℝ) (k : ℕ) := ⌊x*k⌋₊

theorem approximation (hx : 0 < x) :
    Tendsto (fun k : ℕ => share k (indexAt x k)) atTop (𝓝 x) := by
  have hh := tendsto_const_nhds (x:=x) (f:=atTop (α:=ℕ))
  have hv := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh' := hh.sub hv
  rw [sub_zero] at hh'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh' hh
  · filter_upwards [eventually_gt_atTop 0] with k hk
    rw [share,indexAt,le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [Nat.lt_floor_add_one (x*(k:ℝ))]
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [share,indexAt,div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

end
end Theory.KitaevCut.Odds
