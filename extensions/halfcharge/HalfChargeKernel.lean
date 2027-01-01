import HalfChargeLift

/-!
# Correspondence between negative eigenvalues and directed kernel vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.HalfCharge
open Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

theorem equation :
    chargeAt t r n i *ᵥ v = 0 ↔ D t n *ᵥ v = (-r) • (raise n i *ᵥ v) := by
  rw [chargeAt,add_mulVec,smul_mulVec,add_eq_zero_iff_eq_neg,neg_smul]

theorem extract (ht : 0 < t) (hi : i < n)
    (hv : chargeAt t r n i *ᵥ v = 0) :
    liftMatrix t n i *ᵥ (raise n i *ᵥ v) = v := by
  apply complement ht hi
  rw [equation] at hv
  rw [hv]
  exact (sector n i).smul_mem _ (projected v i)

theorem forward (ht : 0 < t) (hi : i < n)
    (hv : chargeAt t r n i *ᵥ v = 0) :
    small t n i *ᵥ (raise n i *ᵥ v) = (-r) • (raise n i *ᵥ v) := by
  rw [small,← mulVec_mulVec _ (D t n),extract ht hi hv]
  exact equation.mp hv

theorem reverse_map (ht : 0 < t) (hi : i < n) (hz : z ∈ sector n i)
    (he : small t n i *ᵥ z = (-r) • z) :
    chargeAt t r n i *ᵥ (liftMatrix t n i *ᵥ z) = 0 := by
  rw [equation,reconstruct ht hi hz,mulVec_mulVec]
  exact he

theorem exact_test (ht : 0 < t) (hi : i < n) (r : ℝ) :
    (chargeAt t r n i).det = 0 ↔
      ∃ z ∈ sector n i, z ≠ 0 ∧ small t n i *ᵥ z = (-r) • z := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨_,projected v i,?_,forward ht hi he⟩
    intro eq
    have h := extract ht hi he
    rw [eq,mulVec_zero] at h
    exact hv h.symm
  · rintro ⟨z,hz,hp,he⟩
    refine ⟨_,?_,reverse_map ht hi hz he⟩
    intro eq
    have h := reconstruct ht hi hz
    rw [eq,mulVec_zero] at h
    exact hp h.symm

end
end Theory.KitaevCut.HalfCharge
