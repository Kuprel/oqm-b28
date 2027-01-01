import PartialBasisBond

/-! Consequences of a return of positive bulk density at all sufficiently large sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PartialBasis
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

def failure (m n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot (n+1+m)) (lastRoot (n+1+m)), 0 < t ∧ (D t (n+1+m)).det = 0 ∧
  ∃ u, Good (D t (n+1+m)) u 0 ∧
    (∀ j < n+1+m, expectation u m ≤ expectation u j) ∧
    2 * (BondMoment.slope u 0 + expectation u 0) +
      ((↑(n+1+m) : ℝ)-2) * expectation u m ≤ 0 ∧
    (∀ s, ∃ j, (changeAt m n s *ᵥ u) j < 0) ∧
    ((∃ i, entryAt m n u i false ≤ 0) ∨ ∃ i j,
      entryAt m n u i false * entryAt m n u j false +
      entryAt m n u i true * entryAt m n u j true < 0)

theorem split_failure {k : ℕ} (e : WeakBond.obstruction k) :
    ∃ m n, k = n+1+m ∧ 0 < m ∧ m ≤ n ∧ failure m n := by
  obtain ⟨t,hx,ht,det,i,hi,hn,h,hh,_,u,v,hu,hv,_,_,_,_,_,hk,hm,hb⟩ := e
  let n := k-1-i
  have eq : k = n+1+i := by dsimp [n]; omega
  refine ⟨i,n,eq,hi,by omega,?_⟩
  clear_value n
  subst k
  exact ⟨t,hx,ht,det,u,hu,hm,hb,witness i n u hk⟩

def test (k : ℕ) : Prop :=
  ∀ m n : ℕ, k = n+1+m → 0 < m → m ≤ n →
    ∀ t ∈ Ioo (firstRoot (n+1+m)) (lastRoot (n+1+m)), 0 < t → (D t (n+1+m)).det = 0 →
    ∀ u, Good (D t (n+1+m)) u 0 →
    (∀ j < n+1+m, expectation u m ≤ expectation u j) →
      ∃ s, clause m n u s

theorem excluded {k : ℕ} (e : test k) :
    ¬ ∃ m n, k = n+1+m ∧ 0 < m ∧ m ≤ n ∧ failure m n := by
  rintro ⟨m,n,hk,hm,hl,t,hx,ht,det,u,hu,hmin,_,f,_⟩
  obtain ⟨s,hs⟩ := e m n hk hm hl t hx ht det u hu hmin
  obtain ⟨j,hj⟩ := f s
  exact hj.not_ge (hs j)

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ k in atTop, ∃ m n, k = n+1+m ∧ 0 < m ∧ m ≤ n ∧ failure m n :=
  (WeakBond.necessary hp hfail).mono fun _ h => split_failure h

theorem single (h : ∃ᶠ k in atTop, test k) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded ok bad

end
end Theory.KitaevCut.PartialBasis
