import TurnFlowWitness

/-!
# Excluding a return by a uniform linear bound along neighboring cuts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.TurnFlow
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u y w : V n} {v : V (n+1)} {K c b : ℝ}


open Turn KinkSquare


def covered (n : ℕ) (K : ℝ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    ∀ r ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)), 0 < t → t < r → r ≤ 1 →
    ∀ u, Good (D t n) u 0 → u ⬝ᵥ (direction n *ᵥ u) ≤ 0 → certificate K r u

theorem excludes (h : covered n K) : ¬ witness K n := by
  rintro ⟨t,r,u,v,ht,htr,hr,hi,hj,hu,hv,hw,-,-,hl⟩
  exact excluded_by_certificate (ht.trans htr) hv (h t hi r hj ht htr hr u hu hw) hl

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) (hK : 0 ≤ K) :
    Summable (harmonic {n | ¬ witness K n}) := by
  obtain ⟨_,_,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  exact rare h hK

theorem frequent (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) (hK : 0 ≤ K) :
    ∃ᶠ n in atTop, witness K n := by
  intro h
  exact large_of_cofinal {n | ¬ witness K n} h (necessary hp hfail hK)

theorem single (hK : 0 ≤ K) (h : ∀ᶠ n in atTop, ¬ witness K n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  exact frequent hp fail hK h

theorem single_certificate (hK : 0 ≤ K) (h : ∀ᶠ n in atTop, covered n K) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 :=
  single hp hK (h.mono fun _ hn => excludes hn)

theorem single_linear (hK : 0 ≤ K)
    (h : ∀ᶠ n in atTop, ∀ (t r : ℝ) (u : V n) (v : V (n+1)),
      0 < t → t < r → r ≤ 1 → Good (D t n) u 0 → Good (D r (n+1)) v 0 →
      -(K * ((n:ℝ)+1) * (u ⬝ᵥ added v)) ≤ (T n *ᵥ (direction n *ᵥ u)) ⬝ᵥ added v) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single hp hK
  filter_upwards [h] with n hn
  rintro ⟨t,r,u,v,ht,htr,hr,-,-,hu,hv,-,-,-,hl⟩
  exact hl.not_ge (hn t r u v ht htr hr hu hv)

theorem single_flux (hK : 0 ≤ K)
    (h : ∀ᶠ n in atTop, ∀ (t r : ℝ) (u : V n) (v : V (n+1)),
      0 < t → t < r → r ≤ 1 → Good (D t n) u 0 → Good (D r (n+1)) v 0 →
      flux u ⬝ᵥ added v ≤ K * ((n:ℝ)+1) * (u ⬝ᵥ added v)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single hp hK
  filter_upwards [h] with n hn
  rintro ⟨t,r,u,v,ht,htr,hr,-,-,hu,hv,-,-,hf,-⟩
  have e := added_pos ht (ht.trans htr) hu hv
  have w : 0 < ((n:ℝ)+1) * (u ⬝ᵥ added v) := by positivity
  unfold highFlux at hf
  linarith only [hf,hn t r u v ht htr hr hu hv,w,mul_nonneg hK w.le]

end
end Theory.KitaevCut.TurnFlow
