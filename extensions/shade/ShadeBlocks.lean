import ShadeFlips

/-!
# Block recurrences for the two move matrices
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Shade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

abbrev plain (n : ℕ) := realOf (ordinary n)
abbrev paint (n : ℕ) := realOf (marked n)
abbrev idle (n : ℕ) := realOf (natural n)

theorem plain_eq (n : ℕ) :
    plain (n+1) = (fromBlocks (plain n + (4:ℝ) • 1) 0 0 (plain n + (4:ℝ) • J n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  ext i j
  cases i <;> cases j <;>
    simp only [plain,realOf,ordinary,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.zero_apply] <;> simp [both_eq]

theorem paint_eq (n : ℕ) :
    paint (n+1) = (fromBlocks (paint n + (4:ℝ) • 1) ((2:ℝ) • T n) ((2:ℝ) • T n)
      (paint n) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  ext i j
  cases i <;> cases j <;>
    simp only [paint,realOf,marked,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply] <;> simp [first_eq]

theorem block_pair (A B C E : Mat n) (x : Vec (n+1)) :
    kept (n:=n) (fromBlocks A B C E *ᵥ x) = A *ᵥ kept x + B *ᵥ added x ∧
    added (n:=n) (fromBlocks A B C E *ᵥ x) = C *ᵥ kept x + E *ᵥ added x := by
  constructor
  · funext i
    exact congrFun (fromBlocks_mulVec A B C E x) (Sum.inl i)
  · funext i
    exact congrFun (fromBlocks_mulVec A B C E x) (Sum.inr i)

theorem extra (A : Mat n) (x : Vec n) :
    (A + (4:ℝ) • 1) *ᵥ x = A *ᵥ x + (4:ℝ) • x := by
  rw [add_mulVec,smul_mulVec,one_mulVec]

theorem halves_plain (x : Vec (n+1)) :
    kept (plain (n+1) *ᵥ x) = plain n *ᵥ kept x + (4:ℝ) • kept x ∧
    added (plain (n+1) *ᵥ x) = plain n *ᵥ added x + (4:ℝ) • (J n *ᵥ added x) := by
  rw [plain_eq]
  have h := block_pair (plain n + (4:ℝ) • 1) 0 0 (plain n + (4:ℝ) • J n) x
  refine ⟨h.1.trans ?_,h.2.trans ?_⟩
  · rw [zero_mulVec,add_zero]
    exact extra _ _
  · rw [zero_mulVec,zero_add,add_mulVec,smul_mulVec]

theorem halves_paint (x : Vec (n+1)) :
    kept (paint (n+1) *ᵥ x) = paint n *ᵥ kept x + (4:ℝ) • kept x +
      (2:ℝ) • (T n *ᵥ added x) ∧
    added (paint (n+1) *ᵥ x) = (2:ℝ) • (T n *ᵥ kept x) + paint n *ᵥ added x := by
  rw [paint_eq]
  have h := block_pair (paint n + (4:ℝ) • 1) ((2:ℝ) • T n) ((2:ℝ) • T n) (paint n) x
  refine ⟨h.1.trans ?_,h.2.trans ?_⟩
  · exact congrArg₂ (· + ·) (extra _ _) (smul_mulVec ..)
  · rw [smul_mulVec]

theorem plain_zero : plain 0 = 0 := by ext i j;simp [plain,realOf,ordinary]
theorem paint_zero : paint 0 = 0 := by ext i j;simp [paint,realOf,marked]

theorem two_symm (n : ℕ) : (plain n)ᵀ = plain n ∧ (paint n)ᵀ = paint n := by
  have h (i j : Cube n) (t : ℝ) (ht : 0 < t) :
      plain n j i + t * paint n j i = plain n i j + t * paint n i j :=
    congrFun (congrFun (layer_symm ht n) i) j
  constructor <;> ext i j <;> rw [transpose_apply] <;>
    linarith only [h i j 1 (by norm_num),h i j 2 (by norm_num)]

theorem symm_idle (n : ℕ) : (idle n)ᵀ = idle n := by
  unfold idle
  rw [real_natural,transpose_add,transpose_one]
  exact congrArg (fun M => 1 + M) (two_symm n).1

theorem symm_paint (n : ℕ) : (paint n)ᵀ = paint n := (two_symm n).2

end
end Theory.KitaevCut.Shade
