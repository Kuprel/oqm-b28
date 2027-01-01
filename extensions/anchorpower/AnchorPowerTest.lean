import AnchorPowerMoment

/-! An obstruction at positive roots expressed without eigenvectors. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.AnchorPower
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorAngle

def test (k : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot k) (lastRoot k), 0 < t → (D t k).det = 0 →
    ∀ m n : ℕ, k = n+1+m → 0 < m → 0 < n → ∀ z,
    ∃ᶠ j : ℕ in atTop, 0 ≤ moment m n ((step t (n+1+m) ^ j) *ᵥ start (n+1+m)) z

def obstruction (k : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot k) (lastRoot k), 0 < t ∧ (D t k).det = 0 ∧
    ∃ m n, k = n+1+m ∧ 0 < m ∧ 0 < n ∧ ∃ z,
    ∀ᶠ j : ℕ in atTop, moment m n ((step t (n+1+m) ^ j) *ᵥ start (n+1+m)) z < 0

theorem transfer {k : ℕ} (h : test k) : AnchorAngle.test k := by
  intro t hx ht hd m n hk hm hn u hu z
  exact passed m n ht u hu z (h t hx ht hd m n hk hm hn z)

theorem derive {k : ℕ} (g : AnchorAngle.obstruction k) : obstruction k := by
  obtain ⟨t,hx,ht,det,m,n,hk,hm,hn,u,hu,z,hz⟩ := g
  exact ⟨t,hx,ht,det,m,n,hk,hm,hn,z,sign m n ht u hu z hz⟩

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ k in atTop, obstruction k :=
  (AnchorAngle.necessary hp hfail).mono fun _ h => derive h

theorem single (h : ∃ᶠ k in atTop, test k) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 :=
  AnchorAngle.single hp (h.mono fun _ ok => transfer ok)

end
end Theory.KitaevCut.AnchorPower
