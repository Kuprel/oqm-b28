import OneFieldStrict

/-!
# Two zeros on the same one-site line at every sufficiently large size
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.OneField
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

open Turn

def obstruction (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), ∃ i : ℕ, 0 < i ∧ i < n ∧
    ∃ r ∈ Ioo 0 (1-t), ∃ u v,
      Good (D t n) u 0 ∧ Good (changeField t r n i) v 0 ∧
      u ⬝ᵥ (spin n i *ᵥ u) < 0 ∧ u ⬝ᵥ (spin n i *ᵥ v) = 0

theorem double (ht : 0 < t) (hx : t ∈ Ioo (firstRoot n) (lastRoot n))
    {u : Cube n → ℝ} (hu : Good (D t n) u 0)
    (hz : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) : obstruction n := by
  obtain ⟨i,hi,hn,h⟩ := negative ht hu hz
  obtain ⟨r,hr,v,hv,he⟩ := another ht hu h
  exact ⟨t,hx,i,hi,hn,r,⟨hr.1,strict_bound ht hr.1 hi hn.le hv⟩,u,v,hu,hv,h,he⟩

def test (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), (D t n).det = 0 →
    ∀ i : ℕ, 0 < i → i < n → ∀ r ∈ Ioo 0 (1-t), (changeField t r n i).det ≠ 0

theorem excluded (h : test n) : ¬ obstruction n := by
  rintro ⟨t,ht,i,hi,hn,r,hr,u,v,hu,hv,-⟩
  have d : (D t n).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨u,hu.ne,by rw [hu.eig,zero_smul]⟩
  exact h t ht d i hi hn r hr (Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨v,hv.ne,by rw [hv.eig,zero_smul]⟩)

theorem eigenvalue {v : Cube n → ℝ} (hv : Good (changeField t r n i) v 0) :
    (-(spin n i * D t n)) *ᵥ v = r • v := by
  have h := hv.eig
  rw [changeField,add_mulVec,smul_mulVec,zero_smul,add_eq_zero_iff_eq_neg] at h
  rw [neg_mulVec,← mulVec_mulVec,h,mulVec_neg,mulVec_smul,mulVec_mulVec,square,one_mulVec,neg_neg]

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, obstruction n := by
  obtain ⟨k,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  exact double (h.falls j).pos (h.inside j) hu hl

theorem single (h : ∃ᶠ n in atTop, test n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded ok bad

end
end Theory.KitaevCut.OneField
