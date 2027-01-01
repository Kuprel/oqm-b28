import BandCell

/-!
# A density criterion with no walk length threshold
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Band
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory
variable {x y w d g M θ : ℝ} {l : ℕ}

open Cluster

def Target (N s : ℕ) := 98*(2*N) < 1049*s ∧ 50000*(s+1) < 7973*(2*N)

def Miss (n m N : ℕ) :=
  ∃ s, Target N s ∧ ∀ k i, InCell N s k i →
    (chosenSingle n k).coeff i + (m * Nat.log 2 (n+1)) * (bothStarts n k).coeff i <
      (chosenEmpty n k).coeff i

def Cover (n m N : ℕ) :=
  ∀ s, Target N s → ∃ k i, InCell N s k i ∧
    (chosenEmpty n k).coeff i ≤
      (chosenSingle n k).coeff i + (m * Nat.log 2 (n+1)) * (bothStarts n k).coeff i

theorem missing (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ N in atTop, Miss n m N := by
  obtain ⟨r,_,ha,hb,h⟩ := Band.necessary hp fail
  filter_upwards [h _ _ ha hb m] with n hn
  filter_upwards [empty_cell (gap hn)] with N hN
  obtain ⟨s,hs,ht,hu⟩ := hN
  exact ⟨s,⟨((relevant_iff _ _).mpr hs).1,((relevant_iff _ _).mpr ht).2⟩,hu⟩

theorem dense (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (m : ℕ) (test : ∃ᶠ n in atTop, ∃ᶠ N in atTop, Cover n m N) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨n,hn,hf⟩ := (test.and_eventually (missing hp h m)).exists
  obtain ⟨N,hN,s,hs,ht⟩ := (hn.and_eventually hf).exists
  obtain ⟨k,i,hi,he⟩ := hN s hs
  exact (ht k i hi).not_ge he

theorem local_dense (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∀ q : ℝ, 98/1049 < q → q < 7973/50000 →
      ∃ a b : ℝ, a < q ∧ q < b ∧ ∃ m : ℕ, ∃ᶠ n in atTop, ∃ᶠ N in atTop,
        ∀ s : ℕ, Inside N s a b → Inside N (s+1) a b →
          ∃ k i, InCell N s k i ∧ ¬ Loss n k (allowance m n) i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨r,_,hl,hu,h⟩ := Band.necessary hp h
  obtain ⟨a,b,ha,hb,m,ht⟩ := test _ hl hu
  obtain ⟨n,hn,hf⟩ := (ht.and_eventually (h a b ha hb m)).exists
  obtain ⟨N,hN,s,hs,ht,hu⟩ := (hn.and_eventually (empty_cell (gap hf))).exists
  obtain ⟨k,i,hi,he⟩ := hN s hs ht
  exact he (hu k i hi)

end
end Theory.KitaevCut.Band
