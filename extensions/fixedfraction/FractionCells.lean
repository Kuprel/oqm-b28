import FractionRational

/-!
# A grid test allowing different chain sizes in each cell
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Fraction
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Cluster
variable {x y w f : ℝ} {l : ℕ}

/-- The same fraction at a sequence of unbounded lengths, at a single cut. -/
def Passes (n k l i : ℕ) : Prop :=
  ∃ᶠ j : ℕ in atTop, (chosenEmpty n (k*j)).coeff (i*j) ≤
    (chosenSingle n (k*j)).coeff (i*j) + l * (bothStarts n (k*j)).coeff (i*j)

theorem incompatible (h : Along n k l i) (h' : Passes n k l i) : False := by
  obtain ⟨j,hj,hj'⟩ := (h'.and_eventually h).exists
  exact hj'.not_ge hj

/-- A missed cell is fixed before the choice of all sufficiently large cuts. -/
def Missed (M N l s : ℕ) :=
  Target N s ∧ ∀ n ≥ M, ∀ k i, InCell N s k i → Along n k l i

theorem missing (hs : Stretch y r) (ha : 98/1049 < Zoom.rate r)
    (hb : Zoom.rate r < 7973/50000) (l : ℕ) :
    ∃ M : ℕ, ∀ᶠ N in atTop, ∃ s, Missed M N l s := by
  obtain ⟨u,v,hu,huv,_,h⟩ := fixed_interval hs ha hb l
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨M,?_⟩
  filter_upwards [cell_exists hu huv] with N hN
  obtain ⟨s,hs',ht⟩ := hN
  have hf := (relevant_iff N s).mpr (hM M le_rfl _ _ hs').1
  have hg := (relevant_iff N (s+1)).mpr (hM M le_rfl _ _ ht).1
  refine ⟨s,⟨hf.1,hg.2⟩,fun n hn k i hi => ?_⟩
  exact (hM n hn k i (cell_subset hs' ht hi)).2

theorem location (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ y r, Stretch y r ∧ 98/1049 < Zoom.rate r ∧ Zoom.rate r < 7973/50000 := by
  obtain ⟨y,r,hs⟩ := stretch hp fail
  have hr := hs.1.trans hs.2.1
  refine ⟨y,r,hs,Zoom.numeric_lower.trans_lt (Zoom.rate_mono rootLimit_mem.1 hr),?_⟩
  rcases hs.2.2.1.eq_or_lt with he|he
  · rw [he]; exact Zoom.numeric_upper hp
  exact (Zoom.rate_mono (rootLimit_mem.1.trans hr.le) he).trans (Zoom.numeric_upper hp)

def Complete (M N l : ℕ) :=
  ∀ s, Target N s → ∃ n ≥ M, ∃ k i, InCell N s k i ∧ Passes n k l i

theorem dense (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (l : ℕ) (test : ∀ M, ∃ᶠ N in atTop, Complete M N l) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨y,r,hs,ha,hb⟩ := location hp fail
  obtain ⟨M,hm⟩ := missing hs ha hb l
  obtain ⟨N,hN,s,ht,h⟩ := ((test M).and_eventually hm).exists
  obtain ⟨n,hn,k,i,hi,hh⟩ := hN s ht
  exact incompatible (h n hn k i hi) hh

end
end Theory.KitaevCut.Fraction
