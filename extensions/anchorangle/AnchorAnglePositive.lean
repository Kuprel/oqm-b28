import AnchorAngleRotate

/-! The single check on the two orientations implies a nonnegative bond form. -/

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

def exchange (m n : ℕ) := box (T m) 1 (T n)

theorem commute (m n : ℕ) (a b : ℝ) :
    change m n a b * skip (n+1+m) m = exchange m n * change m n a b := by
  have e : skip (n+1+m) m = box (L m) 1 (T n) := by
    ext p q
    obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n m).surjective p
    obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n m).surjective q
    rw [skip_at,box_at]
  rw [change,exchange,e,box_mul,box_mul,(W_dual 0 m).right]
  simp only [one_mul,mul_one]

theorem entry_nonneg (m n : ℕ) (i j : Cube (n+1+m)) : 0 ≤ exchange m n i j := by
  obtain ⟨⟨l,r,k⟩,rfl⟩ := (pack n m).surjective i
  obtain ⟨⟨l',r',k'⟩,rfl⟩ := (pack n m).surjective j
  rw [exchange,box_at]
  refine mul_nonneg ((site zero_lt_one m).tpos l l')
    (mul_nonneg ?_ ((site zero_lt_one n).tpos k k'))
  rw [Matrix.one_apply]
  split <;> norm_num

theorem identity (m n : ℕ) (u : V (n+1+m)) (a b : ℝ) :
    (change m n a b *ᵥ u) ⬝ᵥ (exchange m n *ᵥ (change m n a b *ᵥ u)) =
    (a^2+b^2) * expectation u m := by
  rw [mulVec_mulVec,← commute,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,mulVec_mulVec,change_norm,smul_mulVec,one_mulVec,smul_dotProduct,
    smul_eq_mul,expectation]

theorem bond (m n : ℕ) (u : V (n+1+m)) (hu : ∀ j, 0 < u j)
    (e : check m n u) (e' : check n m (turn m n *ᵥ u)) : 0 ≤ expectation u m := by
  have g := rotate m n u e ((reflected m n u).mp e')
  have hm : 0 < (base m n u false)^2 + (base m n u true)^2 :=
    add_pos_of_pos_of_nonneg (pow_pos (base_pos m n u hu false) 2) (sq_nonneg _)
  apply nonneg_of_mul_nonneg_right _ hm
  rw [← identity]
  apply Finset.sum_nonneg
  intro i _
  refine mul_nonneg (g i) (Finset.sum_nonneg ?_)
  exact fun j _ => mul_nonneg (entry_nonneg m n i j) (g j)

end
end Theory.KitaevCut.AnchorAngle
