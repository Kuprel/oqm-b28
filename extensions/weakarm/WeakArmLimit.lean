import WeakArmGap

/-! Bounds on both gaps using the two independent ground energies. -/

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

variable {d : ℝ}

theorem limit (hd : Lower t d n i) (hd0 : 0 ≤ d) (hh : h ∈ Ioo (0:ℝ) 1)
    (hu : Good (D t n) u 0) (hv : Good (link t h n i) v 0)
    (hz : u ⬝ᵥ (skip n i *ᵥ v) = 0)
    (hg : Gap (D t n) u c ∨ Gap (link t h n i) v c) :
    √c * (√d - expectation u i) ≤ 1-d := by
  have cp : 0 ≤ c := hg.elim (fun h => h.1) (fun h => h.1)
  have a := (disc hd hh hu hv).1
  have b := barrier hd hh hu hv hg
  have k : 0 < h-d := by nlinarith [hh.1,hh.2]
  have r : √c * √d ≤ h-d := by
    have e : (√c * √d)^2 = c*d := by rw [mul_pow,Real.sq_sqrt cp,Real.sq_sqrt hd0]
    nlinarith only [e,b,k]
  have p := angle hu.unit hv.unit hz
  have w := (mul_le_mul_of_nonneg_left p cp).trans (space hu hv hg)
  have s : -(√c * expectation u i) ≤ 1-h := by
    have e : (√c * expectation u i)^2 = c*(expectation u i)^2 := by
      rw [mul_pow,Real.sq_sqrt cp]
    nlinarith only [e,w,hh.2]
  linarith only [r,s]

def constraints (t h a b : ℝ) (i : ℕ) (u v : V n) : Prop :=
  let d := a^2+b^2
  2*t^2 ≤ d ∧ d < h^2 ∧
    (h-d)^2 * (u ⬝ᵥ v)^2 ≤ (1-d)*(h^2-d) ∧
    ∀ c, Gap (D t n) u c ∨ Gap (link t h n i) v c →
      c*d ≤ (h-d)^2 ∧ c * (expectation u i)^2 ≤ (1-h)^2 ∧
        √c * (√d - expectation u i) ≤ 1-d

theorem conditions (ht : 0 < t) (idx : i < n) (hh : h ∈ Ioo (0:ℝ) 1)
    (hu : Good (D t n) u 0) (hv : Good (link t h n i) v 0)
    (hz : u ⬝ᵥ (skip n i *ᵥ v) = 0)
    {x : V i} {y : V (n-1-i)}
    (hx : Good (arm t i) x a) (hy : Good (arm t (n-1-i)) y b) :
    constraints t h a b i u v := by
  have hd := WeakArm.lower ht idx hx hy
  have x' := signed_lower ht hx
  have y' := signed_lower ht hy
  have l : 2*t^2 ≤ a^2+b^2 := by nlinarith
  refine ⟨l,strict ht idx hd hh hu hv,(disc hd hh hu hv).2,?_⟩
  intro g hg
  have cp : 0 ≤ g := hg.elim (fun h => h.1) (fun h => h.1)
  exact ⟨barrier hd hh hu hv hg,
    (mul_le_mul_of_nonneg_left (angle hu.unit hv.unit hz) cp).trans (space hu hv hg),
    limit hd (by positivity) hh hu hv hz hg⟩

end
end Theory.KitaevCut.WeakArm
