import PartialBasisLeft

/-! Rotate the junction while changing to a Walsh basis on the left arm. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PartialBasis
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

def pivot (s : ℝ) : Bit := (1+s) • X + (1-s) • Z

def changeAt (m n : ℕ) (s : ℝ) := box (had m) (pivot s) (1 : Mat n)

def mass (m : ℕ) (s : ℝ) : ℝ := 2^m * (2*(1+s^2))

theorem mass_pos (m : ℕ) (s : ℝ) : 0 < mass m s := by unfold mass; positivity

theorem pivot_square (s : ℝ) :
    (pivot s)ᵀ * pivot s = (2*(1+s^2)) • (1 : Bit) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [pivot,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_bool,X,Z] <;> ring

theorem normalized (m n : ℕ) (s : ℝ) :
    (changeAt m n s)ᵀ * changeAt m n s = mass m s • (1 : Mat (n+1+m)) := by
  rw [changeAt,box_tr,box_mul,had_square,pivot_square,transpose_one,one_mul]
  ext i j
  obtain ⟨⟨l,r,k⟩,rfl⟩ := (pack n m).surjective i
  obtain ⟨⟨l',r',k'⟩,rfl⟩ := (pack n m).surjective j
  rw [box_at,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,one_at]
  simp only [mass,smul_eq_mul]
  ring

theorem pairing (m n : ℕ) (s : ℝ) (u v : V (n+1+m)) :
    (changeAt m n s *ᵥ u) ⬝ᵥ (changeAt m n s *ᵥ v) = mass m s * (u ⬝ᵥ v) := by
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,normalized,smul_mulVec,one_mulVec,
    smul_dotProduct,smul_eq_mul]

def both (m n : ℕ) := box (invert m) 1 (T n)

theorem both_nonneg (m n : ℕ) (i j : Cube (n+1+m)) : 0 ≤ both m n i j := by
  obtain ⟨⟨l,r,k⟩,rfl⟩ := (pack n m).surjective i
  obtain ⟨⟨l',r',k'⟩,rfl⟩ := (pack n m).surjective j
  rw [both,box_at]
  refine mul_nonneg (inverse_nonneg m l l') (mul_nonneg ?_ ((site zero_lt_one n).tpos k k'))
  rw [Matrix.one_apply]
  split <;> norm_num

theorem move (m n : ℕ) (s : ℝ) :
    changeAt m n s * skip (n+1+m) m = both m n * changeAt m n s := by
  have e : skip (n+1+m) m = box (L m) 1 (T n) := by
    ext a b
    obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n m).surjective a
    obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n m).surjective b
    rw [skip_at,box_at]
  rw [changeAt,both,e,box_mul,box_mul,exchange]
  simp only [one_mul,mul_one]

end
end Theory.KitaevCut.PartialBasis
