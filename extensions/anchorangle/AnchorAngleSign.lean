import AnchorAnglePair

/-! Anchor the rotation at the empty configuration of the two arms. -/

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

def base (m n : ℕ) (u : V (n+1+m)) (i : Bool) := pair m n u (vac m) (vac n) i

def check (m n : ℕ) (u : V (n+1+m)) : Prop := ∀ x y,
  0 ≤ base m n u false * pair m n u x y false -
      base m n u true * pair m n u x y true

def otherCheck (m n : ℕ) (u : V (n+1+m)) : Prop := ∀ x y,
  0 ≤ base m n u false * pair m n u x y true +
      base m n u true * pair m n u x y false

theorem reflected (m n : ℕ) (u : V (n+1+m)) :
    check n m (turn m n *ᵥ u) ↔ otherCheck m n u := by
  have h (x : Cube m) (y : Cube n) :
      base n m (turn m n *ᵥ u) false * pair n m (turn m n *ᵥ u) y x false -
      base n m (turn m n *ᵥ u) true * pair n m (turn m n *ᵥ u) y x true =
      base m n u false * pair m n u x y true + base m n u true * pair m n u x y false := by
    unfold base
    rw [(exchange_pair m n u _ _).1,(exchange_pair m n u _ _).1,
      (exchange_pair m n u _ _).2,(exchange_pair m n u _ _).2]
    have e : f^2 = 1/2 := by rw [sq,f_sq]
    ring_nf
    rw [e]
    ring
  constructor
  · exact fun g x y => (h x y) ▸ g y x
  · exact fun g y x => (h x y).symm ▸ g x y

theorem base_pos (m n : ℕ) (u : V (n+1+m)) (hu : ∀ x, 0 < u x) (i : Bool) :
    0 < base m n u i := by
  rw [base,pair,left,mulVec,dotProduct,← Equiv.sum_comp (pack n m)]
  apply Finset.sum_pos'
  · rintro ⟨l,j,r⟩ _
    rw [box_at,vacuum_row]
    apply mul_nonneg _ (hu _).le
    rw [Matrix.one_apply,Matrix.one_apply]
    split <;> split <;> have e := f_pos <;> positivity
  · refine ⟨(vac m,i,vac n),mem_univ _,?_⟩
    rw [box_at,vacuum_row,Matrix.one_apply_eq,Matrix.one_apply_eq,mul_one,mul_one]
    exact mul_pos (pow_pos f_pos _) (hu _)

end
end Theory.KitaevCut.AnchorAngle
