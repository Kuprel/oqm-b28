import TiltFieldInverse

/-!
# A fixed matrix at the unperturbed root would have a negative real eigenvalue
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.TiltField
open Matrix Filter Set Join KitaevLimit OneField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

def failure (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), ∃ i : ℕ, 0 < i ∧ i < n ∧
    ∃ r : ℝ, 0 < r ∧ ∃ u v, Good (D t n) u 0 ∧
      Positive (chargeAt t r n i) v 0 ∧ u ⬝ᵥ (raise n i *ᵥ v) = 0 ∧
      product t n i *ᵥ v = (-r) • v

theorem directed (h : OneField.obstruction n) : failure n := by
  obtain ⟨t,ht,i,hp,hi,_,_,u,_,hu,_,hl,_⟩ := h
  have ht0 := (firstRoot_least n).1.1.trans ht.1
  obtain ⟨r,hr,v,hv,e⟩ := new_zero ht0 hi hu hl
  exact ⟨t,ht,i,hp,hi,r,hr,u,v,hu,hv,e,eigen ht0 hi hv⟩

def testAt (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), (D t n).det = 0 →
    ∀ i : ℕ, 0 < i → i < n → ∀ s : ℝ, s < 0 → ∀ v, (∀ x, 0 < v x) →
      product t n i *ᵥ v ≠ s • v

theorem excluded (h : testAt n) : ¬ failure n := by
  rintro ⟨t,ht,i,hp,hi,r,hr,u,v,hu,hv,_,e⟩
  have d : (D t n).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨u,hu.ne,by rw [hu.eig,zero_smul]⟩
  exact h t ht d i hp hi (-r) (neg_neg_of_pos hr) v hv.pos e

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, failure n := by
  filter_upwards [OneField.necessary hp hfail] with n h
  exact directed h

theorem single (h : ∃ᶠ n in atTop, testAt n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded ok bad

end
end Theory.KitaevCut.TiltField
