import LowMirrorQuadratic

/-!
# Left-half criteria using linear or quadratic checks
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.LowMirror
open HalfCharge Turn Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

def options (t : ℝ) (i : ℕ) (u : Cube n → ℝ) : Prop :=
  0 < localSlope u 0 + ((n:ℝ)-1)*(u ⬝ᵥ (raise n i *ᵥ u)) ∨
  ∃ c : ℝ, Gap t c u ∧
    ((∃ q, certificate t c i u q) ∨ (∃ Q, checks t c i u Q))

def testAt (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), t ∈ Ioo (49/500 : ℝ) (798/4601) →
    ∀ u, Good (D t n) u 0 → ∀ i : ℕ, 0 < i → 2*i ≤ n →
      (∀ j ≤ n, localSlope u i ≤ localSlope u j) → options t i u

theorem excluded (h : testAt n) : ¬ Selected t i u := by
  intro a
  rcases h t a.inside a.bounds u a.good i a.start a.left a.least with lo | ⟨c,hc,b⟩
  · exact lo.not_ge a.loss
  rcases b with ⟨q,hq⟩|⟨Q,hQ⟩
  · exact no_certificate a hc q hq
  · exact no_checks a hc Q hQ

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem single (h : ∃ᶠ n in atTop, testAt n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra bad
  obtain ⟨_,ok,_,_,_,a⟩ := (h.and_eventually (necessary hp bad)).exists
  exact excluded ok a

theorem single_simple (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (49/500 : ℝ) (798/4601),
    ∀ u, Good (D t n) u 0 → ∀ i : ℕ, 0 < i → 2*i ≤ n →
      ∀ z, candidate t i u z → 0 ≤ cost t i 1 z ∨ 0 ≤ cost t i (liftMatrix t n i) z) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra bad
  obtain ⟨n,ok,t,i,u,a⟩ := (h.and_eventually (necessary hp bad)).exists
  obtain ⟨z,hz,r,hr,hb,he,_⟩ := witness a
  rcases ok t a.bounds u a.good i a.start a.left z hz with b|b
  · exact (identity_negative he hr hb hz).not_ge b
  · exact (lift_negative he hr hb hz).not_ge b

end
end Theory.KitaevCut.LowMirror
