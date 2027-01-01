import MirrorSiteHalf

/-!
# Cofinal tests on just one representative of each reflected pair
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.MirrorSite
open ReflectCut OneField Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

open TiltField

def options (t : ℝ) (n i : ℕ) (u : V n) : Prop :=
  (0 ≤ u ⬝ᵥ (spin n i *ᵥ u)) ∨
  (0 ≤ u ⬝ᵥ (spin n (n-i) *ᵥ u)) ∨
  (¬ directed t n i) ∨ (¬ directed t n (n-i)) ∨
  (∀ r ∈ Ioo 0 (1-t), (changeField t r n i).det ≠ 0 ∨ (changeField t r n (n-i)).det ≠ 0)

def testHalf (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), ∀ u, Good (D t n) u 0 →
    ∀ i : ℕ, 0 < i → 2*i ≤ n → options t n i u

theorem excluded (h : testHalf n) : ¬ turns n := by
  rintro ⟨t,ht,u,hu,i,hi,hb,x,y,b,d,r,hr,a,c⟩
  rcases h t ht u hu i hi hb with v|v|v|v|v
  · exact x.not_ge v
  · exact y.not_ge v
  · exact v b
  · exact v d
  · exact (v r hr).elim (fun no => no a) (fun no => no c)

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, turns n := by
  filter_upwards [OneField.necessary hp hfail] with n h
  exact half h

theorem single (h : ∃ᶠ n in atTop, testHalf n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded ok bad

theorem single_left (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    ∀ u, Good (D t n) u 0 → ∀ i : ℕ, 0 < i → 2*i ≤ n →
      0 ≤ u ⬝ᵥ (spin n i *ᵥ u)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 :=
  single hp (h.mono fun _ ok t ht u hu i hi hb => Or.inl (ok t ht u hu i hi hb))

end
end Theory.KitaevCut.MirrorSite
