import RenewalBlocks

/-!
# Cancellation of the interior charge

The data `W,b,c` in the block equation are series, with the two stripping
identities for `b,c` included explicitly. In the analytic construction
`b = S_l W` and `c = 2 P W + e S_r W`. These identities and the prescribed
constant are the only facts about the zero runs used for cancellation.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
noncomputable section

def stripRight (f : Series) : Series := fun w => f (w ++ [true])

def proj (f : Series) : Series := endOne f + f [] • empty

def equation (e : ℝ) (W b c : Series) : Series :=
  plus e W + stripRight c - (2 : ℝ) • (W ⋆ᵣ y) - e • tailAt true b +
    e • (W ⋆ᵣ y ⋆ᵣ b) - c ⋆ᵣ y ⋆ᵣ W - (2 : ℝ) • (W ⋆ᵣ y ⋆ᵣ x ⋆ᵣ W)

structure Solves (e : ℝ) (W b c : Series) : Prop where
  even : grade W = W
  prescribed : W [] = e / 2
  constants : c [] - e * b [] = 2 * W []
  left : (empty - x) ⋆ᵣ b = b [] • empty + y ⋆ᵣ tailAt true b - x ⋆ᵣ W
  right : c ⋆ᵣ (empty - x) =
    c [] • empty + stripRight c ⋆ᵣ y - (e • W + (2 : ℝ) • proj W) ⋆ᵣ x
  vanishes : equation e W b c = 0

def leftTerm (e : ℝ) (b : Series) : Series := (-e) • (b ⋆ᵣ y)
def rightTerm (c : Series) : Series := -(y ⋆ᵣ c)
def interior (e : ℝ) (W : Series) : Series :=
  charge e (block W) + (2 : ℝ) • (y ⋆ᵣ W ⋆ᵣ y ⋆ᵣ (y + x ⋆ᵣ W ⋆ᵣ y))

variable {e : ℝ} {W b c : Series}

theorem charge_block (he : grade W = W) :
    charge e (block W) = e • y + e • (x ⋆ᵣ W ⋆ᵣ y) - y ⋆ᵣ plus e W ⋆ᵣ y -
      y ⋆ᵣ (e • W + (2 : ℝ) • proj W) ⋆ᵣ x := by
  simp only [block, charge_add, charge_mul, charge_x, charge_y, grade_y, he,
    endOne_neg, end_y, toggle_mul, toggle_y, plus, proj, add_mul, mul_add, neg_mul,
    smul_mul, mul_smul, empty_mul]
  module

theorem charge_trial (he : grade W = W) :
    charge e (trial W) = interior e W ⋆ᵣ trial W + block W ⋆ᵣ charge e (trial W) := by
  have h := congrArg (charge e) (expand W)
  rw [charge_add, charge_empty, zero_add, charge_mul, grade_block W he, end_block, toggle_trial] at h
  refine h.trans ?_
  simp only [interior, add_mul, smul_mul, assoc]
  abel

theorem decompose (h : Solves e W b c) :
    interior e W = (empty - block W) ⋆ᵣ leftTerm e b - rightTerm c ⋆ᵣ (empty - block W) := by
  have h0 : c [] = e * b [] + e := by linarith [h.prescribed, h.constants]
  have hG : y ⋆ᵣ equation e W b c ⋆ᵣ y = 0 := by rw [h.vanishes, zero_mul, mul_zero]
  have hB : empty - block W = (empty - x) - y ⋆ᵣ W ⋆ᵣ y := by
    rw [block, sub_add_eq_sub_sub]
  rw [interior, charge_block h.even, hB, leftTerm, rightTerm]
  rw [sub_mul, mul_smul, ← assoc (empty - x) b y, h.left, neg_mul, mul_sub (y ⋆ᵣ c), assoc y c, h.right]
  simp only [equation, add_mul, mul_add, sub_mul, mul_sub, smul_mul,
    mul_smul, empty_mul, mul_empty, assoc, h0] at hG ⊢
  apply sub_eq_zero.mp
  rw [← neg_zero (G := Series), ← hG]
  module

/-- Only the two end terms remain at every length. -/
theorem cancellation (h : Solves e W b c) :
    charge e (trial W) = leftTerm e b ⋆ᵣ trial W - trial W ⋆ᵣ rightTerm c := by
  refine unique (interior e W ⋆ᵣ trial W) (block_nil W) (charge_trial h.even) ?_
  have h2 : (empty - block W) ⋆ᵣ trial W = empty := by
    rw [sub_mul, empty_mul, sub_eq_iff_eq_add]
    exact expand W
  rw [decompose h, sub_mul, assoc (rightTerm c), h2, mul_empty, sub_mul empty,
    empty_mul, mul_sub, sub_mul, assoc, ← assoc (block W) (trial W)]
  have h3 : block W ⋆ᵣ trial W = trial W - empty := (eq_sub_iff_add_eq.mpr
    (by rw [add_comm]; exact (expand W).symm))
  rw [h3, sub_mul, empty_mul]
  abel

end
end Theory.KitaevCut.Renewal
