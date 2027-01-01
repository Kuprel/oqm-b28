import HalfSiteProject

/-!
# The inverse of the slope and the nilpotent field
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.HalfSite
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

def back (t : ℝ) (n i : ℕ) := (slopeAt t n i)⁻¹ * D t n
def transfer (t : ℝ) (n i : ℕ) := D t n * back t n i

theorem slope_swap (t : ℝ) (n i : ℕ) :
    slopeAt t n i * raise n i = raise n i * slopeAt t n i := by
  rw [slopeAt,add_mul,mul_add,Matrix.mul_assoc,nil,mul_zero,zero_add,
    ← Matrix.mul_assoc (raise n i) (raise n i),nil,zero_mul,add_zero,Matrix.mul_assoc]

theorem inverse_swap (ht : 0 < t) (hi : i < n) :
    (slopeAt t n i)⁻¹ * raise n i = raise n i * (slopeAt t n i)⁻¹ := by
  have h := invertible ht hi
  have e := congrArg (fun X => (slopeAt t n i)⁻¹ * X * (slopeAt t n i)⁻¹)
    (slope_swap t n i)
  rw [← Matrix.mul_assoc,nonsing_inv_mul _ h,one_mul,Matrix.mul_assoc,
      Matrix.mul_assoc,mul_nonsing_inv _ h,mul_one] at e
  exact e.symm

theorem resolution (ht : 0 < t) (hi : i < n) :
    back t n i * raise n i + raise n i * back t n i = 1 := by
  rw [back,← Matrix.mul_assoc (raise n i),← inverse_swap ht hi,Matrix.mul_assoc,
    Matrix.mul_assoc,← mul_add]
  exact nonsing_inv_mul _ (invertible ht hi)

theorem transfer_swap (ht : 0 < t) (hi : i < n) :
    transfer t n i * raise n i = raise n i * transfer t n i := by
  have e := eq_sub_of_add_eq (resolution ht hi)
  have f := eq_sub_of_add_eq (show raise n i * D t n + D t n * raise n i =
      slopeAt t n i from add_comm _ _)
  rw [transfer,Matrix.mul_assoc,e,mul_sub,mul_one,← Matrix.mul_assoc (raise n i) (D t n),
    f,sub_mul,← Matrix.mul_assoc]
  have g : slopeAt t n i * back t n i = D t n := by
    rw [back,← Matrix.mul_assoc,mul_nonsing_inv _ (invertible ht hi),one_mul]
  rw [g]

end
end Theory.KitaevCut.HalfSite
