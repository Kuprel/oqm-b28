import CascadeWindow

/-!
# A lower bound on the number of grid points with large excess
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cascade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

open scoped Classical

theorem tally_enlarge (hw : w ≤ x) (hr : r ≤ b) (n k : ℕ) (d : ℝ) :
    tally n k x r d ≤ tally n k w b d := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,hx,hy,hf⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,hw.trans_lt hx,hy.trans_le hr,hf⟩

theorem count_lower (hn : 0 < n) (hx : 0 < x) (hr : x < r) (hr' : r ≤ 1)
    (hb : bulk r = 0) (hc : 0 < c) (hm : c*((n:ℝ)+1) ≤ (signed n x)^2)
    (hk : ∀ i ∈ range (n+1), Ready n k (point n i))
    (hg : -Real.log c ≤ g) (hg' : 0 ≤ g) (he : 9 * Real.exp g ^ 2 ≤ (n:ℝ)+1)
    (hd : 0 ≤ d) (hcost : rate x d * (r-x) ≤ g/2) :
    g*((n:ℝ)+1) ≤ 6 * Real.exp g * (tally n k x r d : ℝ) := by
  have hl := height_gap (hx.trans hr) hb hc hm hg he
  have hu := grid_sum hn hx hr hr' hb hk hd hg' (floor_large he) (floor_spec n g).le
  have h : g/2 ≤ (tally n k x r d : ℝ) * (3*Real.exp g/((n:ℝ)+1)) := by
    linarith only [hl,hu,hcost]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)] at h
  linarith only [h]

def Tail (a b M : ℝ) : Prop :=
  ∃ G : ℝ, 1 ≤ G ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop, ∀ g : ℝ,
    G ≤ g → 9 * Real.exp g ^ 2 ≤ (n:ℝ)+1 →
      ∀ d : ℝ, 0 ≤ d → d ≤ M*g →
        g*((n:ℝ)+1) ≤ 6 * Real.exp g * (tally n k a b d : ℝ)

theorem tall (hs : Stretch y r) (hm : 0 ≤ M) (hw : w < r) (hb : r ≤ b) :
    Tail w b M := by
  obtain ⟨x,hx,hx',hr,hf,hcost⟩ := window hs hm hw
  obtain ⟨hy,_,hr',hz,_⟩ := hs
  have hx₀ := (rootLimit_mem.1.trans_lt hy).trans hx'
  have hr₁ : r ≤ 1 := (hr'.trans (lastLimit_lt 0).le).trans
    (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2
  obtain ⟨c,hc,hpos⟩ := positive_cost hx₀ hf
  refine ⟨max 1 (-Real.log c),le_max_left _ _,?_⟩
  filter_upwards [hpos,eventually_gt_atTop 0] with n hn hn'
  filter_upwards [grid_ready hn'] with k hk
  intro g hg he d hd hd'
  obtain ⟨h1,h2⟩ := max_le_iff.mp hg
  refine (count_lower hn' hx₀ hr hr₁ hz hc hn hk h2
    ((show (0:ℝ) ≤ 1 by norm_num).trans h1) he hd (hcost _ _ hd h1 hd')).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (tally_enlarge hx.le hb n k d)) (by positivity)

theorem forced_tail (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ r, rootLimit < r ∧ r ≤ lastLimit ∧ bulk r = 0 ∧
      ∀ w < r, ∀ M : ℝ, 0 ≤ M → Tail w r M := by
  obtain ⟨y,r,hs⟩ := stretch hp fail
  exact ⟨r,hs.1.trans hs.2.1,hs.2.2.1,hs.2.2.2.1,fun _ hw _ hm => tall hs hm hw le_rfl⟩

theorem global_tail (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (hm : 0 ≤ M) :
    Tail rootLimit lastLimit M := by
  obtain ⟨y,r,hs⟩ := stretch hp fail
  exact tall hs hm (hs.1.trans hs.2.1) hs.2.2.1

end
end Theory.KitaevCut.Cascade
