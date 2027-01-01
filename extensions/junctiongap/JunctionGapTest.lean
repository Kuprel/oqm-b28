import JunctionGapProduct

/-! A necessary spectral band for the two separated arms at a candidate bond. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.JunctionGap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

def band (t h : ℝ) (m n : ℕ) : Prop :=
  ∀ a b c (x : V m) (y : V n), 0 ≤ c →
    Good (arm t m) x a → Good (other t n) y b →
    excited (arm t m) x a c → excited (other t n) y b c →
    (a^2+b^2)*(a^2+b^2+c) ≤ h^2

theorem at_bond (ht : 0 < t) (hh : h ∈ Ioo (0:ℝ) 1) (idx : i < n)
    (hu : Good (D t n) u 0) (hv : Good (link t h n i) v 0) :
    band t h i (n-1-i) := by
  have e : ∀ (k : ℕ) (w z : V (k+1+i)), Good (D t (k+1+i)) w 0 →
      Good (link t h (k+1+i) i) z 0 → band t h i k := by
    intro k w z hw hz _ _ _ _ _ hc hx hy ex ey
    exact product_bound ht hc hw hz hh hx hy ex ey
  have f := e (n-1-i)
  rw [show (n-1-i)+1+i = n by omega] at f
  exact f u v hu hv

def obstruction (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧ (D t n).det = 0 ∧
    ∃ i, 0 < i ∧ 2*i < n ∧ ∃ h ∈ Ioo t 1, ∃ u v,
    Good (D t n) u 0 ∧ Good (link t h n i) v 0 ∧
    u ⬝ᵥ (skip n i *ᵥ v) = 0 ∧ expectation u i < 0 ∧
    (∀ j < n, expectation u i ≤ expectation u j) ∧
    2 * (BondMoment.slope u 0 + expectation u 0) + ((n:ℝ)-2) * expectation u i ≤ 0 ∧
    band t h i (n-1-i) ∧
    ∀ a b (x : V i) (y : V (n-1-i)), Good (arm t i) x a → Good (arm t (n-1-i)) y b →
      constraints t h a b i u v

theorem strengthen (e : WeakArm.obstruction n) : obstruction n := by
  obtain ⟨t,hx,ht,det,i,hi,hn,h,hh,u,v,hu,hv,hz,hk,hm,hb,ha⟩ := e
  exact ⟨t,hx,ht,det,i,hi,hn,h,hh,u,v,hu,hv,hz,hk,hm,hb,
    at_bond ht ⟨ht.trans hh.1,hh.2⟩ (by omega) hu hv,ha⟩

def test (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t → (D t n).det = 0 →
    ∀ i : ℕ, 0 < i → 2*i < n → ∀ u, Good (D t n) u 0 →
    expectation u i < 0 → (∀ j < n, expectation u i ≤ expectation u j) →
    ∀ h ∈ Ioo t 1, band t h i (n-1-i) → (link t h n i).det ≠ 0

theorem excluded (g : test n) : ¬ obstruction n := by
  rintro ⟨t,hx,ht,det,i,hi,hn,h,hh,u,v,hu,hv,_,hk,hm,_,he,_⟩
  exact g t hx ht det i hi hn u hu hk hm h hh he
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv.ne,by rw [hv.eig,zero_smul]⟩)

theorem outside (hband : band t h m n) (hc : 0 ≤ c)
    (hx : Good (arm t m) x a) (hy : Good (other t n) y b)
    (ex : excited (arm t m) x a c) (ey : excited (other t n) y b c)
    (hh : h ∈ Ioo (0:ℝ) 1) : (a^2+b^2)*(a^2+b^2+c) < 1 :=
  (hband a b c x y hc hx hy ex ey).trans_lt (by nlinarith [hh.1,hh.2])

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, obstruction n :=
  (WeakArm.necessary hp hfail).mono fun _ h => strengthen h

theorem single (h : ∃ᶠ n in atTop, test n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded ok bad

end
end Theory.KitaevCut.JunctionGap
