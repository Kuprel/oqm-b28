import HalfSiteLift

/-!
# Bijection between a directed kernel and an eigenspace of half the dimension
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.HalfSite
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

variable {v : Cube (n+1) → ℝ} {x : Cube n → ℝ}

theorem recover (ht : 0 < t) (hi : i < n+1)
    (h : D t (n+1) *ᵥ v = s • (raise (n+1) i *ᵥ v)) :
    extend t n i *ᵥ (take n i *ᵥ v) = v := by
  rw [mulVec_mulVec,compose ht hi,sub_mulVec,one_mulVec,← mulVec_mulVec,← mulVec_mulVec,h,
    mulVec_smul,mulVec_mulVec,nil,zero_mulVec,smul_zero,mulVec_zero,sub_zero]

theorem restrict (ht : 0 < t) (hi : i < n+1)
    (h : D t (n+1) *ᵥ v = s • (raise (n+1) i *ᵥ v)) :
    small t n i *ᵥ (take n i *ᵥ v) = s • (take n i *ᵥ v) := by
  have e := congrArg (fun A => (embed n i)ᵀ *ᵥ (A *ᵥ (take n i *ᵥ v))) (through ht hi)
  rw [← mulVec_mulVec,recover ht hi h,h,mulVec_smul,mulVec_mulVec,select hi,
    ← mulVec_mulVec,mulVec_mulVec (small t n i *ᵥ (take n i *ᵥ v)),HalfSite.norm hi,one_mulVec] at e
  exact e.symm

theorem lift (ht : 0 < t) (hi : i < n+1)
    (h : small t n i *ᵥ x = s • x) :
    D t (n+1) *ᵥ (extend t n i *ᵥ x) = s • (raise (n+1) i *ᵥ (extend t n i *ᵥ x)) := by
  rw [mulVec_mulVec,through ht hi,← mulVec_mulVec,h,mulVec_smul,
    mulVec_mulVec,creates ht hi]

theorem recover_small (ht : 0 < t) (hi : i < n+1) (x : Cube n → ℝ) :
    take n i *ᵥ (extend t n i *ᵥ x) = x := by
  rw [mulVec_mulVec,returns ht hi,one_mulVec]

theorem correspond (ht : 0 < t) (hi : i < n+1) (s : ℝ) :
    (∃ v ≠ 0, D t (n+1) *ᵥ v = s • (raise (n+1) i *ᵥ v)) ↔
    ∃ x ≠ 0, small t n i *ᵥ x = s • x := by
  constructor
  · rintro ⟨v,hv,h⟩
    refine ⟨_,?_,restrict ht hi h⟩
    intro e
    apply hv
    rw [← recover ht hi h,e,mulVec_zero]
  · rintro ⟨x,hx,h⟩
    refine ⟨_,?_,lift ht hi h⟩
    intro e
    apply hx
    rw [← recover_small ht hi x,e,mulVec_zero]

end
end Theory.KitaevCut.HalfSite
