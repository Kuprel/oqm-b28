import FractionCells

/-!
# The same failing fractions for every large cut
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Fraction
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Cluster

def Blocked (M N l B : ℕ) : Prop :=
  ∃ s w : ℕ, N ≤ B*w ∧ ∀ i, s ≤ i → i < s+w →
    Relevant N i ∧ ∀ n ≥ M, ∀ᶠ j : ℕ in atTop,
    (chosenSingle n (N*j)).coeff (i*j) +
      l * (bothStarts n (N*j)).coeff (i*j) < (chosenEmpty n (N*j)).coeff (i*j)

theorem obstruction (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (l : ℕ) :
    ∃ B M : ℕ, 0 < B ∧ ∀ᶠ N in atTop, Blocked M N l B := by
  obtain ⟨y,r,hs,ha,hb⟩ := location hp fail
  obtain ⟨B,M,hB,h⟩ := uniform_block hs ha hb l
  refine ⟨B,M,hB,?_⟩
  simpa only [Blocked,relevant_iff,Along,Loss] using h

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (l : ℕ) (test : ∀ B M : ℕ, 0 < B → ∃ᶠ N in atTop, ¬ Blocked M N l B) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨B,M,hB,h⟩ := obstruction hp fail l
  obtain ⟨N,hN,hN'⟩ := ((test B M hB).and_eventually h).exists
  exact hN hN'

theorem grid (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (l : ℕ) (test : ∀ M : ℕ, ∃ᶠ N in atTop,
      ∀ i, Relevant N i → ∃ n ≥ M, Passes n N l i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single hp l
  intro B M _
  refine ((test M).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro N ⟨ht,hN⟩ ⟨s,w,hs,hw⟩
  have h : 0 < w := Nat.pos_of_mul_pos_left (hN.trans_le hs)
  have he := hw s le_rfl (Nat.lt_add_of_pos_right h)
  obtain ⟨n,hn,hn'⟩ := ht s he.1
  exact incompatible (he.2 n hn) hn'

theorem diagonal (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (l : ℕ) (test : ∃ᶠ n in atTop, ∀ i, Relevant n i → Passes n n l i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply grid hp l
  intro M
  refine (test.and_eventually (eventually_ge_atTop M)).mono ?_
  exact fun n h i hi => ⟨n,h.2,h.1 i hi⟩

theorem local_test (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∀ z : ℝ, 98/1049 < z → z < 7973/50000 →
      ∃ a b : ℝ, a < z ∧ z < b ∧ ∃ l : ℕ,
        ∀ M, ∃ᶠ N in atTop, ∀ i, Inside N i a b → ∃ n ≥ M, Passes n N l i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨y,r,hs,ha,hb⟩ := location hp fail
  obtain ⟨a,b,ha',hb',l,h⟩ := test _ ha hb
  obtain ⟨B,M,_,hB⟩ := uniform_block hs ha' hb' l
  obtain ⟨N,⟨hN,hp'⟩,s,w,hs',hw⟩ :=
    (((h M).and_eventually (eventually_gt_atTop 0)).and_eventually hB).exists
  have he := hw s le_rfl (Nat.lt_add_of_pos_right (Nat.pos_of_mul_pos_left (hp'.trans_le hs')))
  obtain ⟨n,hn,hn'⟩ := hN _ he.1
  exact incompatible (he.2 n hn) hn'

end
end Theory.KitaevCut.Fraction
