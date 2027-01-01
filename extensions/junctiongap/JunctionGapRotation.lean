import WeakArmTest

/-! Rotate the junction bit after separating the two arms. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.JunctionGap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

structure Rotation (t : ℝ) (i : ℕ) (R : Mat n) : Prop where
  skew : Rᵀ = -R
  square : R * R = -1
  flip : link t 0 n i * R = -(R * link t 0 n i)
  commute : R * skip n i = skip n i * R

theorem rotation_at (m n : ℕ) (t : ℝ) :
    Rotation t m (box (1 : Mat m) (X*Z) (1 : Mat n)) := by
  have rX : X * (X * Z) = -((X * Z) * X) := by
    rw [← mul_assoc,X_sq,one_mul,mul_assoc,ZX,mul_neg,← mul_assoc,X_sq,one_mul,neg_neg]
  have rZ : Z * (X * Z) = -((X * Z) * Z) := by
    rw [← mul_assoc, ZX, neg_mul]
  have e : skip (n+1+m) m = box (L m) 1 (T n) := by
    ext a b
    obtain ⟨⟨x,j,y⟩,rfl⟩ := (pack n m).surjective a
    obtain ⟨⟨x',j',y'⟩,rfl⟩ := (pack n m).surjective b
    rw [skip_at,box_at]
  constructor
  · rw [box_tr,transpose_mul,X_tr,Z_tr,ZX,box_neg,transpose_one,transpose_one]
  · have sq : X * Z * (X * Z) = -1 := by
      rw [← mul_assoc, mul_assoc X Z X, ZX, mul_neg, ← mul_assoc X X Z, X_sq,
        one_mul,neg_mul,Z_sq]
    rw [box_mul,sq,one_mul,one_mul,box_neg,box_one]
  · rw [cut,add_mul,mul_add,box_mul,box_mul,box_mul,box_mul,rX,rZ,box_neg,box_neg]
    simp only [mul_one,one_mul,neg_add]
  · rw [e,box_mul,box_mul]
    simp only [mul_one,one_mul]

theorem exists_rotation (t : ℝ) (idx : i < n) : ∃ R : Mat n, Rotation t i R := by
  have e : ∃ R : Mat ((n-1-i)+1+i), Rotation t i R :=
    ⟨_,rotation_at i (n-1-i) t⟩
  rwa [show (n-1-i)+1+i = n by omega] at e

theorem skew_dot (hr : Rotation t i R) (v u : V n) :
    v ⬝ᵥ (R *ᵥ u) = -((R *ᵥ v) ⬝ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hr.skew,neg_mulVec,neg_dotProduct]

theorem perp (hr : Rotation t i R) (u : V n) :
    u ⬝ᵥ (R *ᵥ u) = 0 := by
  have e := skew_dot hr u u
  rw [dotProduct_comm (R *ᵥ u)] at e
  linarith

theorem isometry (hr : Rotation t i R) (v u : V n) :
    (R *ᵥ v) ⬝ᵥ (R *ᵥ u) = v ⬝ᵥ u := by
  rw [skew_dot hr,mulVec_mulVec,hr.square,neg_mulVec,one_mulVec,neg_dotProduct,neg_neg]

theorem rotated (hr : Rotation t i R) (hu : Good (link t h n i) u 0) :
    link t 0 n i *ᵥ (R *ᵥ u) = -(h • (skip n i *ᵥ (R *ᵥ u))) := by
  rw [mulVec_mulVec,hr.flip,neg_mulVec,← mulVec_mulVec,link_action hu,mulVec_smul,
    mulVec_mulVec,hr.commute,mulVec_mulVec]

end
end Theory.KitaevCut.JunctionGap
