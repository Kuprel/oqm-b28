import MovingCells

/-!
# A common positive fraction of persistent failures at every large cut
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

def Consecutive (n k l B : ℕ) :=
  ∃ s w : ℕ, k ≤ B*w ∧ ∀ i, s ≤ i → i < s+w →
    Relevant k i ∧ ∀ j : ℕ, 0 < j →
      (chosenSingle n (k*j)).coeff (i*j) +
        l * (bothStarts n (k*j)).coeff (i*j) < (chosenEmpty n (k*j)).coeff (i*j)

theorem rows (hs : Stretch y r) (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) (l : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ n in atTop, ∀ᶠ k in atTop, Block n k l B a b := by
  obtain ⟨u,v,hu,huv,_,h⟩ := forced hs ha hb l
  obtain ⟨B,hB,hb⟩ := subblock hu huv
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨K,hK⟩ := eventually_atTop.mp hn
  filter_upwards [hb,eventually_ge_atTop K] with k hk hk'
  obtain ⟨s,w,hw,hi⟩ := hk
  refine ⟨s,w,hw,?_⟩
  intro i hi₁ hi₂
  have he := hi i hi₁ hi₂
  refine ⟨(hK k hk' i he).2,fun j hj => ?_⟩
  exact (hK (k*j) (hk'.trans (Nat.le_mul_of_pos_right k hj)) (i*j) (inside_scale he hj)).1

theorem integer_rows (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (l : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ n in atTop, ∀ᶠ k in atTop, Consecutive n k l B := by
  obtain ⟨y,r,hs,ha,hb⟩ := Fraction.location hp fail
  simpa only [Consecutive,Block,Row,Stuck,Loss,relevant_iff] using rows hs ha hb l

theorem row_test (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (l : ℕ) (test : ∀ B : ℕ, 0 < B → ∃ᶠ n in atTop, ∃ᶠ k in atTop, ¬ Consecutive n k l B) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨B,hB,h⟩ := integer_rows hp fail l
  obtain ⟨n,hn,hk⟩ := ((test B hB).and_eventually h).exists
  obtain ⟨k,hk,hk'⟩ := (hn.and_eventually hk).exists
  exact hk hk'

end
end Theory.KitaevCut.Moving
