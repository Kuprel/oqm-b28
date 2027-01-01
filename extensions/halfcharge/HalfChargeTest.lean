import HalfChargeForm

/-!
# Excluding a second thermodynamic transition by tests at individual sites
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.HalfCharge
open Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

def testAt (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), ∀ i : ℕ, 0 < i → i < n →
    ∀ u, Good (D t n) u 0 → ∃ A : Mat n,
      ∀ z, candidate t i u z → A *ᵥ z ≠ 0 ∧ 0 ≤ cost t i A z

def twoTests (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), ∀ i : ℕ, 0 < i → i < n →
    ∀ u z, Good (D t n) u 0 → candidate t i u z →
      0 ≤ cost t i 1 z ∨ 0 ≤ cost t i (liftMatrix t n i) z

theorem excluded (h : testAt n) : ¬ obstruction n := by
  rintro ⟨t,ht,i,hp,hi,u,z,hu,hz,r,hr,hb,he⟩
  obtain ⟨A,a⟩ := h t ht i hp hi u hu
  exact (negative he hr hb (a z hz).1).not_ge (a z hz).2

theorem excluded_two (h : twoTests n) : ¬ obstruction n := by
  rintro ⟨t,ht,i,hp,hi,u,z,hu,hz,r,hr,hb,he⟩
  rcases h t ht i hp hi u z hu hz with pos | pos
  · exact (identity_negative he hr hb hz).not_ge pos
  · exact (lift_negative he hr hb hz).not_ge pos

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, obstruction n := by
  filter_upwards [TiltField.necessary hp hfail] with n h
  exact reduce h

theorem single (h : ∃ᶠ n in atTop, testAt n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded ok bad

theorem single_two (h : ∃ᶠ n in atTop, twoTests n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded_two ok bad

end
end Theory.KitaevCut.HalfCharge
