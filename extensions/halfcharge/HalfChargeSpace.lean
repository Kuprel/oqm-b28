import TiltFieldTest

/-!
# The kernel of the directed change is a half-dimensional space
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.HalfCharge
open Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

def sector (n i : ℕ) := LinearMap.ker (raise n i).mulVecLin

theorem mem : z ∈ sector n i ↔ raise n i *ᵥ z = 0 := by
  rfl

theorem projected (v : Cube n → ℝ) (i : ℕ) : raise n i *ᵥ v ∈ sector n i := by
  rw [mem,mulVec_mulVec,nil,zero_mulVec]

theorem canonical (hi : i < n) :
    raise n i * (raise n i)ᵀ + (raise n i)ᵀ * raise n i = 1 := by
  have a := OneField.square n i
  have b : (raise n i)ᵀ * (raise n i)ᵀ = 0 := by
    rw [← transpose_mul,nil,transpose_zero]
  rw [← combine hi,add_mul,mul_add,mul_add,nil,b,zero_add,add_zero] at a
  exact a

theorem recover (hi : i < n) (hz : z ∈ sector n i) :
    raise n i *ᵥ ((raise n i)ᵀ *ᵥ z) = z := by
  have h := congrArg (fun A : Mat n => A *ᵥ z) (canonical hi)
  simpa only [add_mulVec, ← mulVec_mulVec, mem.mp hz, mulVec_zero, add_zero, one_mulVec] using h

theorem image (hi : i < n) : LinearMap.range (raise n i).mulVecLin = sector n i := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    exact projected v i
  · exact fun hz => ⟨_,recover hi hz⟩

theorem half_dimension (hi : i < n) :
    2 * Module.finrank ℝ (sector n i) = Fintype.card (Cube n) := by
  have h := LinearMap.finrank_range_add_finrank_ker (raise n i).mulVecLin
  rw [image hi,Module.finrank_pi] at h
  rw [two_mul]
  exact h

end
end Theory.KitaevCut.HalfCharge
