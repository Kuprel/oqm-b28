import CrossControl

/-! # Combining a local inequality with cancelled bulk terms -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Interference
open Closure Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


theorem admissible_sum {A C : Register (n+1)} (hA : Admissible A) (hC : Admissible C) :
    Admissible (A+C) := by
  constructor
  · rw [conjTranspose_add,hA.herm,hC.herm]
  · rw [mul_add,add_mul,hA.anti,hC.anti,neg_add]
  · rw [mul_add,add_mul,hA.incoming,hC.incoming,neg_add]
  · rw [mul_add,add_mul,hA.outgoing,hC.outgoing,neg_add]

theorem eliminate {X Y : Register (n+1)} {W : Register (n+3)}
    (ha : α ∈ Icc 0 (1/2:ℝ)) (hz : densityE α = 0)
    (hx : Cancel α X) (hw : Admissible W)
    {r t v : ℝ} (hr : 0 ≤ r)
    (hsub : 0 ≤ t • bracket (block (n+2) α) W - inside Y)
    (hlow : 0 ≤ X + v • 1 + r • Y) : 0 ≤ v := by
  by_contra! hv
  obtain ⟨A,B,hA,hB,h⟩ := hx
  apply hz.symm.not_lt
  refine positive_of_margin (μ := -v) ha
    (admissible_sum hA (admissible_scale hw (2*r*t))) hB (by linarith) ?_
  rw [bracket_swap,bracket_add,bracket_scale,bracket_swap A,bracket_swap W,
    add_right_comm _ (_ • bracket _ _) _,h,← sub_nonneg]
  have p := add_nonneg (inside_positive hlow) (smul_nonneg hr hsub)
  convert smul_nonneg (show (0:ℝ) ≤ 2 by norm_num) p using 1
  simp only [inside,back_add,front_add,back_smul,front_smul,back_one,front_one]
  module

end
end Theory.KitaevBlock.Interference
