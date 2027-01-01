import HalfSiteLeft

/-!
# A second transition would force two positive eigenvectors with different eigenvalues
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.HalfSite
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

def collision (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)), ∃ i : ℕ, 0 < i ∧ i < n+1 ∧
    ∃ u, Good (D t (n+1)) u 0 ∧ ∃ s : ℝ, s < 0 ∧ ∃ x q,
    (∀ j, 0 < x j) ∧ (∀ j, 0 < q j) ∧ (∀ j, 0 < (extend t n i *ᵥ q) j) ∧
    small t n i *ᵥ x = 0 ∧ small t n i *ᵥ q = s • q ∧
    (small t n i)ᵀ *ᵥ dualRow n i u = 0 ∧
    dualRow n i u ⬝ᵥ x < 0 ∧ dualRow n i u ⬝ᵥ q = 0

theorem two (h : OneField.obstruction (n+1)) : collision n := by
  obtain ⟨t,ht,i,hp,hi,_,_,u,_,hu,_,hl,_⟩ := h
  have ht0 := (firstRoot_least (n+1)).1.1.trans ht.1
  obtain ⟨hx,ex,ey,hxy⟩ := dual_strict ht0 hi hu hl
  obtain ⟨r,hr,v,hv,hm⟩ := new_zero ht0 hi hu hl
  have hpv := (pencil _ _ _ _ _).mp
    (by rw [hv.eig,zero_smul] : chargeAt t r (n+1) i *ᵥ v = 0)
  refine ⟨t,ht,i,hp,hi,u,hu,-r,neg_neg_of_pos hr,_,_,hx,select_pos hi hv.pos,?_,
    ex,HalfSite.restrict ht0 hi hpv,ey,hxy,?_⟩
  · rw [recover ht0 hi hpv]
    exact hv.pos
  · rw [dual_pair hi,hm]

def test (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)), (D t (n+1)).det = 0 →
    ∀ i : ℕ, 0 < i → i < n+1 → ∀ s : ℝ, s < 0 → ∀ q,
      (∀ j, 0 < q j) → small t n i *ᵥ q ≠ s • q

theorem excluded (h : test n) : ¬ collision n := by
  rintro ⟨t,ht,i,hp,hi,u,hu,s,hs,_,q,_,hq,_,_,eq,_⟩
  have d : (D t (n+1)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨u,hu.ne,by rw [hu.eig,zero_smul]⟩
  exact h t ht d i hp hi s hs q hq eq

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, collision n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (OneField.necessary hp hfail)
  exact eventually_atTop.2 ⟨k,fun n hn => two (hk (n+1) (by omega))⟩

theorem single (h : ∃ᶠ n in atTop, test n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (necessary hp fail)).exists
  exact excluded ok bad

end
end Theory.KitaevCut.HalfSite
