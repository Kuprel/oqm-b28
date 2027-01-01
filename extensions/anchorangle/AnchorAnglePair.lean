import AnchorAngleSwap

/-! After transforming only the left arm, reflection acts by a single Hadamard gate. -/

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

theorem at_bit (m n : ℕ) (S : Bit) (z : V (n+1+m)) (x : Cube m) (y : Cube n) (i : Bool) :
    (box (1 : Mat m) S (1 : Mat n) *ᵥ z) (pack n m (x,i,y)) =
      S i false * z (pack n m (x,false,y)) + S i true * z (pack n m (x,true,y)) := by
  rw [mulVec,dotProduct,← Equiv.sum_comp (pack n m)]
  simp [Fintype.sum_prod_type,box_at,Matrix.one_apply,ite_mul,mul_ite,add_comm]

theorem facing (m n : ℕ) (u : V (n+1+m)) (x : Cube m) (y : Cube n) (i : Bool) :
    pair n m (turn m n *ᵥ u) y x i =
      Join.had i false * pair m n u x y false + Join.had i true * pair m n u x y true := by
  unfold pair
  rw [mulVec_mulVec,both_sides,← mulVec_mulVec,← at_bit]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨⟨l,b,r⟩,rfl⟩ := (pack n m).surjective j
  simp only [Join.box,Matrix.submatrix_apply,rev,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.coe_fn_mk]

theorem exchange_pair (m n : ℕ) (u : V (n+1+m)) (x : Cube m) (y : Cube n) :
    pair n m (turn m n *ᵥ u) y x false =
      f * (pair m n u x y false + pair m n u x y true) ∧
    pair n m (turn m n *ᵥ u) y x true =
      f * (pair m n u x y false - pair m n u x y true) := by
  rw [facing,facing]
  simp [Join.had,f,X,Z]
  constructor <;> ring

end
end Theory.KitaevCut.AnchorAngle
