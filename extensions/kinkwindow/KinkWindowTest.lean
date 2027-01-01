import KinkWindowBudget

/-!
# A test for a second transition using only the more distant terms
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkWindow
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}

open Turn

theorem sign {Q : Form} (g : Local t Q) (ht : 0 < t) (hn : 3 ≤ n)
    (hu : Good (D t n) u 0) (hb : 0 ≤ blocks distant n u) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := by
  apply pos_of_mul_pos_right _ ht.le
  rw [Kink.root ht hu]
  linarith only [g.bound ht hn hu,hb]

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

def covered (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t → ∀ u, Good (D t n) u 0 → ∃ Q, Local t Q

def distant_failure (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧
    ∃ u, Good (D t n) u 0 ∧ blocks distant n u < 0

theorem necessary (hc : ∀ᶠ n in atTop, covered n)
    (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, distant_failure n := by
  filter_upwards [hc,Kink.necessary hp hfail,eventually_ge_atTop 3] with n hc h hn
  obtain ⟨t,hb,ht,u,hu,hl,_⟩ := h
  obtain ⟨Q,hq⟩ := hc t hb ht u hu
  exact ⟨t,hb,ht,u,hu,by linarith only [hl,hq.bound ht hn hu]⟩

theorem single (hc : ∀ᶠ n in atTop, covered n)
    (hb : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t →
      ∀ u, Good (D t n) u 0 → 0 ≤ blocks distant n u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra hf
  obtain ⟨n,ok,t,hb,ht,u,hu,hbad⟩ := (hb.and_eventually (necessary hp hc hf)).exists
  exact hbad.not_ge (ok t hb ht u hu)

end
end Theory.KitaevCut.KinkWindow
