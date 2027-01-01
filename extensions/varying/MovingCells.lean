import MovingWindow

/-!
# Long runs of cells blocked at all large cuts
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

def Stops (M N l s : ℕ) :=
  Target N s ∧ ∀ n ≥ M, ∀ᶠ k in atTop, ∀ i, InCell N s k i →
    (chosenSingle n k).coeff i + l * (bothStarts n k).coeff i <
      (chosenEmpty n k).coeff i

def Run (B M N l : ℕ) :=
  ∃ s w : ℕ, N ≤ B*w ∧ ∀ j, s ≤ j → j < s+w → Stops M N l j

theorem cells (hs : Stretch y r) (ha : 98/1049 < Zoom.rate r)
    (hb : Zoom.rate r < 7973/50000) (l : ℕ) :
    ∃ B M : ℕ, 0 < B ∧ ∀ᶠ N in atTop, Run B M N l := by
  obtain ⟨u,v,hu,huv,_,h⟩ := forced hs ha hb l
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  obtain ⟨B,hB,hb⟩ := subblock hu huv
  refine ⟨B+B,M,by omega,?_⟩
  filter_upwards [hb,hM M le_rfl,eventually_gt_atTop B] with N hN hg hnb
  obtain ⟨s,w,hw,hi⟩ := hN
  have h2 : 2 ≤ w := by
    by_contra! h
    have ht := Nat.mul_le_mul_left B (show w ≤ 1 by omega)
    omega
  refine ⟨s,w-1,hw.trans ?_,?_⟩
  · rw [Nat.add_mul,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  intro j hj hj'
  have hf := hi j hj (by omega)
  have hh := hi (j+1) (by omega) (by omega)
  have hp := (relevant_iff _ _).mpr (hg _ hf).2
  have hq := (relevant_iff _ _).mpr (hg _ hh).2
  refine ⟨⟨hp.1,hq.2⟩,fun n hn => ?_⟩
  filter_upwards [hM n hn] with k hk i hi'
  exact (hk i (cell_subset hf hh hi')).1

theorem obstruction (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (l : ℕ) :
    ∃ B M : ℕ, 0 < B ∧ ∀ᶠ N in atTop, Run B M N l := by
  obtain ⟨y,r,hs,ha,hb⟩ := Fraction.location hp fail
  exact cells hs ha hb l

end
end Theory.KitaevCut.Moving
