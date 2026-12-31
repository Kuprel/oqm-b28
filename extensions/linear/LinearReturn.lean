import LinearAdvance

/-!
# A lower bound proportional to the cut length for a necessary loss
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearPass
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Reach
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

/-- A sufficient constant for an interval of parameters starting at c. -/
def fraction (c : ℝ) := c / (13 * Real.exp (35*(1-Real.log c/3)))

theorem fraction_pos (hc : 0 < c) : 0 < fraction c := by
  unfold fraction
  positivity

theorem positive_floor (hc : 0 < c) (hct : c ≤ t) (ht' : t ≤ 1) (hu : Good (D t n) u 0) :
    0 < flow t ⌊fraction c * n⌋₊ u := by
  apply initial_positive (hc.trans_le hct) ht' hu (bound hc hct ht' hu)
  have he := Nat.floor_le (mul_nonneg (fraction_pos hc).le (Nat.cast_nonneg n))
  rw [fraction,div_mul_eq_mul_div] at he
  rw [mul_comm,fraction,div_mul_eq_mul_div]
  exact ((le_div_iff₀ (by positivity)).mp he).trans (mul_le_mul_of_nonneg_right hct
    (Nat.cast_nonneg _))

theorem late (hc : 0 < c) (hct : c ≤ t) (ht' : t ≤ 1) (hu : Good (D t n) u 0)
    (hσ : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    ∃ k > 0, n < 8*(k+1)^2 ∧ fraction c * n < (k:ℝ)+1 ∧
      ∀ᶠ j in atTop, ¬ Pass n k (2*j) t := by
  have ht := hc.trans_le hct
  let m := max (Reach.initial n) ⌊fraction c * n⌋₊
  have hm : 0 < flow t m u := by
    rcases max_choice (Reach.initial n) ⌊fraction c * n⌋₊ with h|h
    · rw [show m = _ from h]
      exact start_pos ht ht' hu (initial_le n)
    · rw [show m = _ from h]
      exact positive_floor hc hct ht' hu
  obtain ⟨k,hk,hl⟩ := losses ht hu hσ hm
  have hp : k ≠ 0 := by
    rintro rfl
    obtain ⟨j,hj⟩ := hl.exists
    exact hj (first_pass ht.le n _)
  have h1 := (le_max_left _ _).trans hk
  have h2 := (le_max_right _ _).trans hk
  refine ⟨k,Nat.pos_of_ne_zero hp,(initial_lt n).trans_le ?_,?_,hl⟩
  · gcongr
  · exact (Nat.lt_floor_add_one _).trans_le (add_le_add_left (Nat.cast_le.mpr h2) _)

theorem necessary (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ c > 0, ∀ᶠ n in atTop, ∃ t ∈ Ioo (firstRoot n) (lastRoot n),
      t ∈ Set.Icc c 1 ∧ (D t n).det = 0 ∧ ∃ k > 0,
        n < 8*(k+1)^2 ∧ fraction c * n < (k:ℝ)+1 ∧ ∀ᶠ j in atTop, ¬ Pass n k (2*j) t := by
  obtain ⟨N,z,hz⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr h)
  have hc := (hz.falls 0).pos
  refine ⟨z 0,hc,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 := hz.falls j
  have ht := hz.grows.monotone (Nat.zero_le j)
  obtain ⟨u,hu,hs⟩ := h1.nonpositive
  exact ⟨_,hz.inside j,⟨ht,hz.bounded _⟩,h1.singular,late hc ht (hz.bounded j) hu hs⟩

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∀ c > 0, ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
      t ∈ Set.Icc c 1 → (D t n).det = 0 →
        ∀ k > 0, n < 8*(k+1)^2 → fraction c * n < (k:ℝ)+1 →
          ∃ᶠ j in atTop, Pass n k (2*j) t) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra he
  obtain ⟨c,hc,h⟩ := necessary hp he
  obtain ⟨n,hn,t,ht,ht',hd,k,hk,hs,hf,hl⟩ := ((test c hc).and_eventually h).exists
  obtain ⟨j,hj,hm⟩ := ((hn t ht ht' hd k hk hs hf).and_eventually hl).exists
  exact hm hj

end
end Theory.KitaevCut.LinearPass
