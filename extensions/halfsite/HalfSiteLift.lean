import HalfSiteAlgebra

/-!
# Exact reconstruction from the empty-site coordinates
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.HalfSite
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

def small (t : ℝ) (n i : ℕ) := take n i * transfer t (n+1) i * (take n i)ᵀ
def extend (t : ℝ) (n i : ℕ) := back t (n+1) i * embed n i

theorem source_zero (n i : ℕ) : raise (n+1) i * embed n i = 0 := by
  rw [embed,← Matrix.mul_assoc,nil,Matrix.zero_mul]

theorem creates (ht : 0 < t) (hi : i < n+1) :
    raise (n+1) i * extend t n i = embed n i := by
  have e := eq_sub_of_add_eq' (resolution ht hi)
  rw [extend,← Matrix.mul_assoc,e,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
    source_zero,Matrix.mul_zero,sub_zero]

theorem returns (ht : 0 < t) (hi : i < n+1) :
    take n i * extend t n i = 1 := by
  rw [← select hi,Matrix.mul_assoc,creates ht hi,HalfSite.norm hi]

theorem through (ht : 0 < t) (hi : i < n+1) :
    D t (n+1) * extend t n i = embed n i * small t n i := by
  rw [extend,← Matrix.mul_assoc,small,← Matrix.mul_assoc (embed n i),
      ← Matrix.mul_assoc,HalfSite.split hi,← transfer_swap ht hi,Matrix.mul_assoc (transfer t (n+1) i)]
  rfl

theorem compose (ht : 0 < t) (hi : i < n+1) :
    extend t n i * take n i =
      1 - (slopeAt t (n+1) i)⁻¹ * (raise (n+1) i * D t (n+1)) := by
  rw [extend,Matrix.mul_assoc,HalfSite.split hi,eq_sub_of_add_eq (resolution ht hi),
    back,← Matrix.mul_assoc (raise (n+1) i),← inverse_swap ht hi,Matrix.mul_assoc]

end
end Theory.KitaevCut.HalfSite
