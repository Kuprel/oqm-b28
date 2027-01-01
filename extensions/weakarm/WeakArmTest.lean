import WeakArmLimit

/-! Single-transition criteria using the independent arm energies and gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakArm
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open scoped Real

def obstruction (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧ (D t n).det = 0 ∧
    ∃ i, 0 < i ∧ 2*i < n ∧ ∃ h ∈ Ioo t 1, ∃ u v,
    Good (D t n) u 0 ∧ Good (link t h n i) v 0 ∧
    u ⬝ᵥ (skip n i *ᵥ v) = 0 ∧ expectation u i < 0 ∧
    (∀ j < n, expectation u i ≤ expectation u j) ∧
    2 * (BondMoment.slope u 0 + expectation u 0) + ((n:ℝ)-2) * expectation u i ≤ 0 ∧
    ∀ a b (x : V i) (y : V (n-1-i)), Good (arm t i) x a → Good (arm t (n-1-i)) y b →
      constraints t h a b i u v

theorem strengthen (e : WeakBond.obstruction n) : obstruction n := by
  obtain ⟨t,hx,ht,det,i,hi,hn,h,hh,_,u,v,hu,hv,_,_,_,_,hz,hk,hm,hb⟩ := e
  refine ⟨t,hx,ht,det,i,hi,hn,h,hh,u,v,hu,hv,hz,hk,hm,hb,?_⟩
  intro a b x y x' y'
  exact conditions ht (by omega) ⟨ht.trans hh.1,hh.2⟩ hu hv hz x' y'

def test (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t → (D t n).det = 0 →
    ∀ i : ℕ, 0 < i → 2*i < n → ∀ u, Good (D t n) u 0 →
    expectation u i < 0 → (∀ j < n, expectation u i ≤ expectation u j) →
    ∃ a b, ∃ (x : V i) (y : V (n-1-i)), Good (arm t i) x a ∧ Good (arm t (n-1-i)) y b ∧
    ((∃ c, Gap (D t n) u c ∧ 1-(a^2+b^2) < √c * (√(a^2+b^2) - expectation u i)) ∨
      ∀ h ∈ Ioo t 1, a^2+b^2 < h^2 → (link t h n i).det ≠ 0)

theorem excluded (g : test n) : ¬ obstruction n := by
  rintro ⟨t,hx,ht,det,i,hi,hn,h,hh,u,v,hu,hv,hz,hk,hm,hb,go⟩
  obtain ⟨a,b,x,y,x',y',k⟩ := g t hx ht det i hi hn u hu hk hm
  have e := go a b x y x' y'
  rcases k with ⟨c,hg,hlt⟩ | hdet
  · exact hlt.not_ge (e.2.2.2 c (.inl hg)).2.2
  · exact hdet h hh e.2.1
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv.ne,by rw [hv.eig,zero_smul]⟩)

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, obstruction n :=
  (WeakBond.necessary hp hfail).mono fun _ h => strengthen h

theorem single (h : ∃ᶠ n in atTop, test n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded ok bad

end
end Theory.KitaevCut.WeakArm
