import PowerWordsTest
import Interval98Bracket

/-! A narrower family of integer matrices using eventual coverage by the proved interval. -/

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

def low (n : ℕ) := (250:ℝ) • idle n + (49:ℝ) • move n

def high (n : ℕ) := (25:ℝ) • idle n + (9:ℝ) • move n

theorem mix (ht : 0 < t) (n : ℕ) :
    step t n = ((9-50*t)/1025) • low n + ((500*t-49)/1025) • high n := by
  rw [split ht,low,high]
  module

theorem inside (ht : 0 < t) (hr : 49/500 ≤ t ∧ t ≤ 9/50)
    (hu : Good (D t n) u 0) (hi : expectation u i < 0) :
    losses (low n) (high n) i :=
  witness (by linarith [hr.2] : 0 ≤ (9-50*t)/1025)
    (by linarith [hr.1] : 0 ≤ (500*t-49)/1025) (mix ht n) ht hu hi

theorem covered : ∀ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    49 / 500 ≤ t ∧ t ≤ 9 / 50 := by
  have h := Count.Interval98.bracket.2.2.1
  have h' : lastLimit < 9/50 := by linarith only [h]
  filter_upwards [lastRoot_tendsto.eventually (gt_mem_nhds h')] with n hn
  intro t ht
  exact ⟨Count.Interval98.limit_lower.trans ((rootLimit_lt n).trans ht.1).le,
    (ht.2.trans hn).le⟩

def simultaneous (n : ℕ) : Prop :=
  ∃ i, 0 < i ∧ 2*i < n ∧ losses (idle n) (move n) i ∧ losses (low n) (high n) i

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem both (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, simultaneous n := by
  filter_upwards [WeakBond.necessary hp hfail,covered] with n h f
  obtain ⟨t,hx,ht,_,i,hi,hn,_,_,_,u,_,hu,_,_,_,_,_,_,hk,_⟩ := h
  exact ⟨i,hi,hn,plain ht hu hk,inside ht (f t hx) hu hk⟩

theorem single_range (h : ∃ᶠ n in atTop, ∀ i : ℕ, 0 < i → 2*i < n →
    ∃ l r : Bool, ∃ᶠ j : ℕ in atTop,
      ¬ badPair (low n) (high n) (seed n l) (seed n r) i j j) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨n,ok,i,hi,hn,_,bad⟩ := (h.and_eventually (both hp fail)).exists
  obtain ⟨l,r,f⟩ := ok i hi hn
  obtain ⟨⟨j,k⟩,e⟩ := eventually_atTop.1 (bad l r)
  obtain ⟨a,no,le⟩ := (f.and_eventually (eventually_ge_atTop (max j k))).exists
  exact no (e (a,a) ⟨le_trans (le_max_left _ _) le,le_trans (le_max_right _ _) le⟩)

end
end Theory.KitaevCut.PowerWords
