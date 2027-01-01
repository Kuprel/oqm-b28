import AnchorAngleSign

/-! The vacuum values determine a rotation up to positive scaling. -/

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

def gate (a b : ℝ) : Bit := a • (1 : Bit) + b • (X*Z)

def change (m n : ℕ) (a b : ℝ) := box (W m) (gate a b) (1 : Mat n)

theorem gate_norm (a b : ℝ) : (gate a b)ᵀ * gate a b = (a^2+b^2) • (1 : Bit) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [gate,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_bool,X,Z] <;> ring

theorem change_norm (m n : ℕ) (a b : ℝ) :
    (change m n a b)ᵀ * change m n a b = (a^2+b^2) • (1 : Mat (n+1+m)) := by
  rw [change,box_tr,box_mul,W_norm,gate_norm,transpose_one,one_mul]
  ext i j
  obtain ⟨⟨l,r,k⟩,rfl⟩ := (pack n m).surjective i
  obtain ⟨⟨l',r',k'⟩,rfl⟩ := (pack n m).surjective j
  rw [box_at,Matrix.smul_apply,Matrix.smul_apply,one_at]
  simp only [smul_eq_mul]
  ring

theorem components (m n : ℕ) (u : V (n+1+m)) (a b : ℝ)
    (x : Cube m) (y : Cube n) :
    (change m n a b *ᵥ u) (pack n m (x,false,y)) =
      a * pair m n u x y false - b * pair m n u x y true ∧
    (change m n a b *ᵥ u) (pack n m (x,true,y)) =
      a * pair m n u x y true + b * pair m n u x y false := by
  have e : change m n a b = box (1 : Mat m) (gate a b) (1 : Mat n) * left m n := by
    rw [change,left,box_mul,one_mul,mul_one,one_mul]
  rw [e,← mulVec_mulVec,at_bit,at_bit]
  constructor <;> simp [gate,pair,Matrix.mul_apply,X,Z] <;> ring

theorem rotate (m n : ℕ) (u : V (n+1+m)) (e : check m n u)
    (e' : otherCheck m n u) (j : Cube (n+1+m)) :
    0 ≤ (change m n (base m n u false) (base m n u true) *ᵥ u) j := by
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n m).surjective j
  have p := components m n u (base m n u false) (base m n u true) x y
  cases i
  · rw [p.1]
    exact e _ _
  · rw [p.2]
    exact e' _ _

end
end Theory.KitaevCut.AnchorAngle
