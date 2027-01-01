import HalfChargeWitness

/-!
# A quadratic test on the half space at the original root
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.HalfCharge
open Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

def cost (t : ℝ) (i : ℕ) (A : Mat n) (z : Cube n → ℝ) :=
  let d := small t n i *ᵥ z
  (1-t^2) * ((A *ᵥ z) ⬝ᵥ (A *ᵥ d)) + t * ((A *ᵥ d) ⬝ᵥ (A *ᵥ d))

theorem eigen_cost (he : small t n i *ᵥ z = (-r) • z) (A : Mat n) :
    cost t i A z = -(r*(1-t^2-t*r)) * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) := by
  unfold cost
  simp only [he,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

theorem negative (he : small t n i *ᵥ z = (-r) • z)
    (hr : 0 < r) (hb : t * r < 1 - t^2)
    {A : Mat n} (hA : A *ᵥ z ≠ 0) : cost t i A z < 0 := by
  rw [eigen_cost he]
  have pos := (dot_self_nonneg (A *ᵥ z)).lt_of_ne (fun e => hA (dot_self_eq_zero' e.symm))
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hr (sub_pos.mpr hb))) pos

theorem lift_ne (h : candidate t i u z) : liftMatrix t n i *ᵥ z ≠ 0 := by
  intro e
  have hp := h.2.2 (vac n)
  rw [e] at hp
  exact lt_irrefl (0:ℝ) hp

theorem lift_negative (he : small t n i *ᵥ z = (-r) • z)
    (hr : 0 < r) (hb : t * r < 1 - t^2)
    (hz : candidate t i u z) :
    cost t i (liftMatrix t n i) z < 0 := negative he hr hb (lift_ne hz)

theorem identity_negative (he : small t n i *ᵥ z = (-r) • z)
    (hr : 0 < r) (hb : t * r < 1 - t^2)
    (hz : candidate t i u z) :
    cost t i 1 z < 0 := negative he hr hb (by rw [one_mulVec]; exact different hz)

end
end Theory.KitaevCut.HalfCharge
