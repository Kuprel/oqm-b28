import MovingRows

/-!
# A cell test allowing both mark counts and fractions to move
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

open Cluster

/-- Length and count may both change on every successful comparison. -/
def Samples (n N l s : ℕ) :=
  ∃ᶠ k in atTop, ∃ i, InCell N s k i ∧
    (chosenEmpty n k).coeff i ≤ (chosenSingle n k).coeff i + l * (bothStarts n k).coeff i

def Covered (M N l : ℕ) :=
  ∀ s, Target N s → ∃ n ≥ M, Samples n N l s

theorem sparse (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (l : ℕ) (test : ∀ B M : ℕ, 0 < B → ∃ᶠ N in atTop, ¬ Run B M N l) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨B,M,hB,h⟩ := obstruction hp fail l
  obtain ⟨N,hN,hN'⟩ := ((test B M hB).and_eventually h).exists
  exact hN hN'

theorem dense (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (l : ℕ) (test : ∀ M, ∃ᶠ N in atTop, Covered M N l) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply sparse hp l
  intro B M _
  refine ((test M).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro N ⟨hN,hN'⟩ ⟨s,w,hw,h⟩
  have hw' := Nat.pos_of_mul_pos_left (hN'.trans_le hw)
  obtain ⟨hs,hh⟩ := h s le_rfl (Nat.lt_add_of_pos_right hw')
  obtain ⟨n,hn,he⟩ := hN s hs
  obtain ⟨k,⟨i,hi,hi'⟩,hk⟩ := (he.and_eventually (hh n hn)).exists
  exact (hk i hi).not_ge hi'

/-- Allow the requested minimum length to depend on the cut.
The cut can be chosen after these lower bounds are given. -/
theorem variable_length (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (l : ℕ) (test : ∀ M, ∀ K : ℕ → ℕ, ∃ᶠ N in atTop, ∀ s, Target N s →
      ∃ n ≥ M, ∃ k ≥ K n, ∃ i, InCell N s k i ∧
        (chosenEmpty n k).coeff i ≤ (chosenSingle n k).coeff i + l * (bothStarts n k).coeff i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨y,r,hs,ha,hb⟩ := Fraction.location hp fail
  obtain ⟨u,v,hu,huv,_,h⟩ := forced hs ha hb l
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  have hh (n : ℕ) : ∃ K, ∀ k ≥ K, M ≤ n → ∀ i, Inside k i u v →
      Loss n k l i ∧ Inside k i (98/1049) (7973/50000) := by
    by_cases hn : M ≤ n
    · obtain ⟨K,hK⟩ := eventually_atTop.mp (hM n hn)
      exact ⟨K,fun k hk _ => hK k hk⟩
    exact ⟨0,fun _ _ hn' => (hn hn').elim⟩
  choose K hK using hh
  obtain ⟨N,hN,⟨s,h₁,h₂⟩,h₃⟩ :=
    ((test M K).and_eventually ((cell_exists hu huv).and (hM M le_rfl))).exists
  have hs' : Target N s :=
    ⟨((relevant_iff _ _).mpr (h₃ _ h₁).2).1,((relevant_iff _ _).mpr (h₃ _ h₂).2).2⟩
  obtain ⟨n,hn,k,hk,i,hi,he⟩ := hN s hs'
  exact (hK n k hk hn i (cell_subset h₁ h₂ hi)).1.not_ge he

end
end Theory.KitaevCut.Moving
