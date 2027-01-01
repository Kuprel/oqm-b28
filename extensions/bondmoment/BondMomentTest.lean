import BondMomentOrder

/-!
# Two spatial tests for the absence of a second transition
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.BondMoment
open ReflectCut OneField Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

open Turn

def failure (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧ ∃ u, Good (D t n) u 0 ∧
    2 * moment u ≤ -(((n:ℝ)+1) * t * slope u 0) ∧ moment u < 0 ∧
    ∃ j : ℕ, 2*j < n ∧ bond n u j < bond n u (n-1-j)

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, failure n := by
  obtain ⟨k,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  have ht := (h.falls j).pos
  have hz := mul_nonpos_of_nonneg_of_nonpos ht.le hl
  rw [value ht hu] at hz
  have hs : 0 < slope u 0 := OneField.first_pos ht hu
  have hr : 0 < (((k+j:ℕ):ℝ)+1) * _ * slope u 0 :=
    mul_pos (mul_pos (by positivity) ht) hs
  exact ⟨_,h.inside j,ht,u,hu,by linarith only [hz],by linarith only [hz,hr],loss ht hu hl⟩

theorem single (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 →
      -(((n:ℝ)+1) * t * slope u 0) < 2 * moment u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,b,-⟩ := (h.and_eventually (necessary hp fail)).exists
  exact b.not_gt (ok t hi ht u hu)

theorem single_order (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 →
      ∀ i : ℕ, 2*i < n → bond n u (n-1-i) ≤ bond n u i) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,-,-,j,hj,no⟩ := (h.and_eventually (necessary hp fail)).exists
  exact no.not_ge (ok t hi ht u hu j hj)

end
end Theory.KitaevCut.BondMoment
