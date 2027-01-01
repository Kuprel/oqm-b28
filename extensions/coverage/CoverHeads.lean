import CoverBudget

/-!
# Isolating one label of either kind
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def still (n : ℕ) : Mat (n+1) :=
  (fromBlocks ((4:ℝ) • (1 : Mat n)) 0 0 ((4:ℝ) • J n) :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

def active (n : ℕ) : Mat (n+1) :=
  (fromBlocks ((4:ℝ) • (1 : Mat n)) ((2:ℝ) • T n) ((2:ℝ) • T n) 0 :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

theorem still_split (n : ℕ) : plain (n+1) = twin (plain n) + still n := by
  rw [plain_eq]
  have h := fromBlocks_add (plain n) (0 : Mat n) 0 (plain n)
    ((4:ℝ) • (1 : Mat n)) 0 0 ((4:ℝ) • J n)
  rw [zero_add] at h
  exact h.symm

theorem active_split (n : ℕ) : paint (n+1) = twin (paint n) + active n := by
  rw [paint_eq]
  have h := fromBlocks_add (paint n) (0 : Mat n) 0 (paint n)
    ((4:ℝ) • (1 : Mat n)) ((2:ℝ) • T n) ((2:ℝ) • T n) 0
  rw [zero_add,add_zero] at h
  exact h.symm

theorem still_pos (n : ℕ) : Positive (still n) := by
  intro i j
  have h := site (by norm_num : (0:ℝ)<1) n
  cases i <;> cases j
  · exact mul_nonneg (by norm_num : (0:ℝ)≤4) ((allowed_one n).pos _ _)
  · exact le_rfl
  · exact le_rfl
  · exact mul_nonneg (by norm_num : (0:ℝ)≤4) (h.jpos _ _)

theorem active_pos (n : ℕ) : Positive (active n) := by
  intro i j
  have h := site (by norm_num : (0:ℝ)<1) n
  cases i <;> cases j
  · exact mul_nonneg (by norm_num : (0:ℝ)≤4) ((allowed_one n).pos _ _)
  · exact mul_nonneg (by norm_num : (0:ℝ)≤2) (h.tpos _ _)
  · exact mul_nonneg (by norm_num : (0:ℝ)≤2) (h.tpos _ _)
  · exact le_rfl

theorem still_allowed (n : ℕ) : Allowed (still n) := by
  refine ⟨still_pos n,?_,?_⟩
  · intro v hv
    have h := block_pair ((4:ℝ) • (1 : Mat n)) 0 0 ((4:ℝ) • J n) v
    simp only [zero_mulVec,add_zero,zero_add,smul_mulVec,one_mulVec] at h
    change kept (still n *ᵥ v) = _ ∧ added (still n *ᵥ v) = _ at h
    rw [split_iff,h.1,h.2,← smul_add,← smul_sub]
    exact ⟨hv.switch.1.scale (by norm_num),hv.switch.2.scale (by norm_num)⟩
  · have h := (two_symm (n+1)).1
    have ht : (twin (plain n))ᵀ = twin (plain n) := by
      have g := fromBlocks_transpose (plain n) (0 : Mat n) 0 (plain n)
      rw [transpose_zero,(two_symm n).1] at g
      exact g
    rw [still_split,transpose_add,ht] at h
    exact add_left_cancel h

theorem active_allowed (n : ℕ) : Allowed (active n) := by
  refine ⟨active_pos n,?_,?_⟩
  · intro v hv
    obtain ⟨h,g⟩ := (split_iff _).mp hv
    have d := block_pair ((4:ℝ) • (1 : Mat n)) ((2:ℝ) • T n) ((2:ℝ) • T n) 0 v
    simp only [zero_mulVec,add_zero,smul_mulVec,one_mulVec] at d
    have h₁ := (h.single.1.add g).scale (by norm_num : (0:ℝ) ≤ 2)
    have h₂ := (g.single.2.add h).scale (by norm_num : (0:ℝ) ≤ 2)
    simp only [mulVec_add,mulVec_sub] at h₁ h₂
    change kept (active n *ᵥ v) = _ ∧ added (active n *ᵥ v) = _ at d
    rw [split_iff,d.1,d.2]
    constructor
    · convert h₁ using 1; module
    · convert h₂ using 1; module
  · have h := (two_symm (n+1)).2
    have ht : (twin (paint n))ᵀ = twin (paint n) := by
      have g := fromBlocks_transpose (paint n) (0 : Mat n) 0 (paint n)
      rw [transpose_zero,(two_symm n).2] at g
      exact g
    rw [active_split,transpose_add,ht] at h
    exact add_left_cancel h

end
end Theory.KitaevCut.Cover
