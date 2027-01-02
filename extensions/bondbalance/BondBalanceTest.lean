import BondBalanceWitness

/-! Consequences for a possible second transition. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.BondBalance
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open Turn MarkedOverlap WeakBond Splice WeakArm
open scoped Topology Real
noncomputable section

variable {n i j m : ℕ} {t a r s p h q d : ℝ} {u v w : V n} {K c b : ℝ}
def obstruction (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧ (D t n).det = 0 ∧
    ∃ i, 0 < i ∧ 2*i < n ∧ ∃ h ∈ Ioo t 1, ∃ u v,
    Good (D t n) u 0 ∧ Good (link t h n i) v 0 ∧
    (∀ x, 0 < v x) ∧ u ⬝ᵥ (skip n i *ᵥ v) = 0 ∧
    flow n i u v = flow n i v u ∧ expectation u i < 0 ∧
    (∀ j < n, expectation u i ≤ expectation u j) ∧
    ∀ d, 0 ≤ d → Lower t d n i → d < h^2 ∧
      (h-d)^2*(u ⬝ᵥ v)^2 + (h+d)^2*((rot n i *ᵥ u) ⬝ᵥ v)^2 ≤ (1-d)*(h^2-d) ∧
      (∀ c, Gap (D t n) u c ∨ Gap (link t h n i) v c →
        c*(d*(1-h)^2 + (h+d)^2*((rot n i *ᵥ u) ⬝ᵥ v)^2) ≤ (h-d)^2*(1-h)^2) ∧
      ¬ witness t (√d) i u

theorem strengthen (bad : WeakBond.obstruction n) : obstruction n := by
  obtain ⟨t,hx,ht,det,i,hi,hn,h,hh,_,u,v,hu,hv,_,vp,_,_,hz,hk,hm,_⟩ := bad
  have h0 := ht.trans hh.1
  have he : h ∈ Ioo (0:ℝ) 1 := ⟨h0,hh.2⟩
  have idx : i < n := by omega
  refine ⟨t,hx,ht,det,i,hi,hn,h,hh,u,v,hu,hv,vp,hz,equal ht h0 hu hv,hk,hm,?_⟩
  intro d hd hd'
  have k := WeakArm.strict ht idx hd' he hu hv
  refine ⟨k,ellipse idx hd' he hu hv,fun c => sharpened idx hd' he hu hv,?_⟩
  have l : √d < h := by nlinarith [Real.sq_sqrt hd, Real.sqrt_nonneg d]
  exact exclude ht h0 hu hv vp hz l hh.2

def test (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t → (D t n).det = 0 →
    ∀ i : ℕ, 0 < i → 2*i < n → ∀ u, Good (D t n) u 0 →
    expectation u i < 0 → (∀ j < n, expectation u i ≤ expectation u j) →
    ∃ a b, ∃ (x : V i) (y : V (n-1-i)), Good (arm t i) x a ∧ Good (arm t (n-1-i)) y b ∧
      witness t (√(a^2+b^2)) i u

theorem excluded (e : test n) : ¬ obstruction n := by
  rintro ⟨t,hx,ht,det,i,hi,hn,h,hh,u,v,hu,hv,vp,hz,he,hk,hm,go⟩
  obtain ⟨a,b,x,y,x',y',w⟩ := e t hx ht det i hi hn u hu hk hm
  have f := go (a^2+b^2) (by positivity) (WeakArm.lower ht (by omega) x' y')
  exact f.2.2.2 w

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
end Theory.KitaevCut.BondBalance
