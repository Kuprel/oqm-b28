import AnchorAngleDual

/-! Reflect a cut at the selected bond and swap the two arms. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.AnchorAngle
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open scoped Kronecker

def turn (m n : ℕ) := reflect (W m) (W n)ᵀ

theorem interchange (m n : ℕ) (t : ℝ) :
    turn m n * D t (n+1+m) = D t (m+1+n) * turn m n := by
  have h := W_dual t m
  have k := transposed t n
  rw [turn,d_join t m n,d_join t n m,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul]
  have a : W m * (D t m + L m) = (D t m + T m) * W m := by
    rw [mul_add,h.charge,h.right,add_mul]
  have b : (W n)ᵀ * (D t n + T n) = (D t n + L n) * (W n)ᵀ := by
    rw [mul_add,k.charge,k.left,add_mul]
  rw [reflect_box a had_X (show (W n)ᵀ * 1 = 1 * (W n)ᵀ by simp),
    reflect_box (show W m * 1 = 1 * W m by simp) had_Z b,
    reflect_box h.right (show Join.had * 1 = 1 * Join.had by simp) k.left]
  congr 1
  exact add_comm _ _

theorem kernel (m n : ℕ) (u : V (n+1+m)) (hu : D t (n+1+m) *ᵥ u = 0) :
    D t (m+1+n) *ᵥ (turn m n *ᵥ u) = 0 := by
  rw [mulVec_mulVec,← interchange,← mulVec_mulVec,hu,mulVec_zero]

def left (m n : ℕ) := box (W m) 1 (1 : Mat n)

def pair (m n : ℕ) (u : V (n+1+m)) (x : Cube m) (y : Cube n) (i : Bool) :=
  (left m n *ᵥ u) (pack n m (x,i,y))

theorem both_sides (m n : ℕ) :
    left n m * turn m n =
      ((1 : Mat m) ⊗ₖ (Join.had ⊗ₖ (1 : Mat n))).submatrix
        (rev m n) (pack n m).symm * left m n := by
  rw [turn,left,left,rev_box,Join.reflect,Join.box,submatrix_mul_equiv,submatrix_mul_equiv,
    ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,
    (W_dual 0 n).iso]
  simp only [one_mul,mul_one]

end
end Theory.KitaevCut.AnchorAngle
