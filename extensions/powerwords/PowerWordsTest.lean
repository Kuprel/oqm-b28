import PowerWordsWitness

/-! A parameter-free criterion for ruling out reentry. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PowerWords
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

def obstruction (n : ℕ) : Prop :=
  ∃ i, 0 < i ∧ 2*i < n ∧ losses (idle n) (move n) i

def test (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → 2*i < n → ∃ l r : Bool,
    ∃ᶠ p : ℕ × ℕ in atTop, ¬ badPair (idle n) (move n) (seed n l) (seed n r) i p.1 p.2

theorem derive (h : WeakBond.obstruction n) : obstruction n := by
  obtain ⟨t,_,ht,_,i,hi,hn,_,_,_,u,_,hu,_,_,_,_,_,_,hk,_⟩ := h
  exact ⟨i,hi,hn,plain ht hu hk⟩

theorem avoid (h : test n) : ¬ obstruction n := by
  rintro ⟨i,hi,hn,bad⟩
  obtain ⟨l,r,ok⟩ := h i hi hn
  obtain ⟨_,no,yes⟩ := (ok.and_eventually (bad l r)).exists
  exact no yes

theorem equal_lengths (h : ∀ i : ℕ, 0 < i → 2*i < n → ∃ l r : Bool,
    ∃ᶠ j : ℕ in atTop, ¬ badPair (idle n) (move n) (seed n l) (seed n r) i j j) :
    test n := by
  intro i hi hn
  obtain ⟨l,r,e⟩ := h i hi hn
  have d : Tendsto (fun x : ℕ => (x,x)) atTop atTop :=
    tendsto_atTop.2 fun p => (eventually_ge_atTop (max p.1 p.2)).mono
      fun _ h => ⟨le_trans (le_max_left _ _) h,le_trans (le_max_right _ _) h⟩
  exact ⟨l,r,fun h => e (d.eventually h)⟩

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ k in atTop, obstruction k :=
  (WeakBond.necessary hp hfail).mono fun _ h => derive h

theorem single (h : ∃ᶠ k in atTop, test k) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact avoid ok bad

end
end Theory.KitaevCut.PowerWords
