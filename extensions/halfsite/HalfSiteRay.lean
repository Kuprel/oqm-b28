import HalfSitePair

/-!
# Every nonpositive real eigenvalue has one positive eigenvector ray
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.HalfSite
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : Matrix ι ι ℝ}

theorem perron_zero (ha : Ready A) (hz : A.det = 0) :
    ∃ u w, Positive A u 0 ∧ Positive Aᵀ w 0 := by
  obtain ⟨u,a,hu⟩ := ha.right
  obtain ⟨w,b,hw⟩ := ha.left
  have e := hu.same hw
  subst b
  have h : a = 0 := by
    by_contra ne
    have hpos (j : ι) : 0 < ((A * A) *ᵥ u) j := by
      rw [hu.square.eig,Pi.smul_apply,smul_eq_mul]
      exact mul_pos (sq_pos_of_ne_zero ne) (hu.pos j)
    have reg := regular ha.neg hu.pos hpos
    rw [det_mul,hz,zero_mul] at reg
    exact not_isUnit_zero reg
  subst a
  exact ⟨u,w,hu,hw⟩
end

theorem pencil (t r : ℝ) (n i : ℕ) (v : Cube n → ℝ) :
    chargeAt t r n i *ᵥ v = 0 ↔ D t n *ᵥ v = (-r) • (raise n i *ᵥ v) := by
  rw [chargeAt,add_mulVec,smul_mulVec,add_eq_zero_iff_eq_neg,neg_smul]

theorem singular (ht : 0 < t) (hi : i < n+1) (r : ℝ) :
    (chargeAt t r (n+1) i).det = 0 ↔
      ∃ x ≠ 0, small t n i *ᵥ x = (-r) • x := by
  rw [← correspond ht hi,← Matrix.exists_mulVec_eq_zero_iff]
  simp only [pencil]

theorem one_ray (ht : 0 < t) (hi : i < n+1) (hs : s ≤ 0)
    (hx : ∃ x ≠ 0, small t n i *ᵥ x = s • x) :
    ∃ q, (∀ y, 0 < q y) ∧ small t n i *ᵥ q = s • q ∧
      ∀ x, small t n i *ᵥ x = s • x → ∃ c : ℝ, x = c • q := by
  have ha := ready ht hi (neg_nonneg.mpr hs)
  have hz := (singular ht hi (-s)).mpr (by rw [neg_neg]; exact hx)
  obtain ⟨v,_,hv,_⟩ := perron_zero ha hz
  have e := (pencil _ _ _ _ _).mp (by rw [hv.eig,zero_smul] : chargeAt t (-s) (n+1) i *ᵥ v = 0)
  rw [neg_neg] at e
  refine ⟨_,select_pos hi hv.pos,restrict ht hi e,?_⟩
  intro x h
  have f : chargeAt t (-s) (n+1) i *ᵥ (extend t n i *ᵥ x) = 0 := by
    rw [pencil,neg_neg]
    exact lift ht hi h
  obtain ⟨c,hc⟩ := hv.square.span ha.neg ha.conn (v := extend t n i *ᵥ x)
    (by rw [← mulVec_mulVec,f,mulVec_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_smul])
  exact ⟨c,by rw [← recover_small ht hi x,hc,mulVec_smul]⟩

end
end Theory.KitaevCut.HalfSite
