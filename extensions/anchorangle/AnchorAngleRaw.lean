import AnchorAngleRows

/-! Rewrite the sign check using the unnormalized Walsh components. -/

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

open PartialBasis

def raw (m n : ℕ) (u : V (n+1+m)) (x : Cube m) (y : Cube n) (i : Bool) :=
  (box (PartialBasis.had m) 1 (1 : Mat n) *ᵥ u) (pack n m (x,i,y))

theorem comparison (m n : ℕ) (u : V (n+1+m)) (x x' : Cube m) (y : Cube n) (i : Bool)
    (h : ∀ j, W m x j = f^m * PartialBasis.had m x' j) :
    pair m n u x y i = f^m * raw m n u x' y i := by
  simp only [pair,left,raw,mulVec,dotProduct,mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨⟨l,b,r⟩,rfl⟩ := (pack n m).surjective j
  simp only [box_at,h]
  ring

theorem base_compare (m n : ℕ) (u : V (n+1+m)) (i : Bool) :
    base m n u i = f^m * raw m n u (vac m) (vac n) i := by
  apply comparison
  intro j
  rw [vacuum_row,had_vacuum,mul_one]

theorem original (m n : ℕ) (u : V (n+1+m)) (x : Cube m) (y : Cube n) :
    entryAt m n u (x,y) false = raw m n u x y false + raw m n u x y true ∧
    entryAt m n u (x,y) true = raw m n u x y false - raw m n u x y true := by
  have e : changeAt m n 0 = box (1 : Mat m) (pivot 0) (1 : Mat n) *
      box (PartialBasis.had m) 1 (1 : Mat n) := by
    rw [changeAt,box_mul,one_mul,mul_one,one_mul]
  unfold entryAt
  rw [e,← mulVec_mulVec,at_bit,at_bit]
  constructor <;> norm_num [raw,pivot,X,Z]
  ring

def moment (m n : ℕ) (u : V (n+1+m)) (z : Label m n) :=
  entryAt m n u (vac m,vac n) true * entryAt m n u z false +
  entryAt m n u (vac m,vac n) false * entryAt m n u z true

theorem product (m n : ℕ) (u : V (n+1+m)) (x : Cube m) (y : Cube n) :
    moment m n u (x,y) = 2 * (raw m n u (vac m) (vac n) false * raw m n u x y false -
      raw m n u (vac m) (vac n) true * raw m n u x y true) := by
  rw [moment,(original m n u _ _).2,(original m n u _ _).1,
    (original m n u _ _).1,(original m n u _ _).2]
  ring

theorem sufficient (m n : ℕ) (u : V (n+1+m)) (h : ∀ z, 0 ≤ moment m n u z) :
    check m n u := by
  intro x y
  obtain ⟨k,hk⟩ := rows m x
  have e := h (k,y)
  rw [product] at e
  rw [base_compare,base_compare,comparison m n u x k y false hk,comparison m n u x k y true hk]
  linarith only [mul_nonneg (sq_nonneg (f^m)) e]

end
end Theory.KitaevCut.AnchorAngle
