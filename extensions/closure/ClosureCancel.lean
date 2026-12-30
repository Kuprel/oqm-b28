import SurfaceRing

/-!
# Local identities at a zero of the thermodynamic density

We work entirely with finite matrices. A test on two extra sites,
together with a telescoping difference, certifies each identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Closure
open Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


def Cancel (α : ℝ) (X : Register (n+1)) : Prop :=
  ∃ (A : Register (n+3)) (B : Register (n+2)), Admissible A ∧ Bᴴ = B ∧
    bracket (block (n+2) α) A + (2:ℝ) • (back B 1 - front 1 B) =
    (2:ℝ) • inside X

variable {X Y : Register (n+1)}

theorem Cancel.add (hx : Cancel α X) (hy : Cancel α Y) :
    Cancel α (X+Y) := by
  obtain ⟨A,B,hA,hB,h⟩ := hx
  obtain ⟨C,D,hC,hD,k⟩ := hy
  refine ⟨A+C,B+D,?_,by rw [conjTranspose_add,hB,hD],?_⟩
  · constructor
    · rw [conjTranspose_add,hA.herm,hC.herm]
    · rw [mul_add,add_mul,hA.anti,hC.anti,neg_add]
    · rw [mul_add,add_mul,hA.incoming,hC.incoming,neg_add]
    · rw [mul_add,add_mul,hA.outgoing,hC.outgoing,neg_add]
  rw [show inside (X+Y) = inside X + inside Y by rw [inside,back_add,front_add];rfl,
    smul_add,← h,← k,back_add,front_add,bracket_swap,bracket_add,
    bracket_swap A,bracket_swap C]
  module

theorem Cancel.scale (hx : Cancel α X) (r : ℝ) : Cancel α (r • X) := by
  obtain ⟨A,B,hA,hB,h⟩ := hx
  refine ⟨r • A,r • B,admissible_scale hA _,by rw [conjTranspose_smul,star_trivial,hB],?_⟩
  rw [show inside (r • X) = r • inside X by rw [inside,back_smul,front_smul];rfl,
    smul_comm (2:ℝ) r,← h,back_smul,front_smul,bracket_swap,bracket_scale,bracket_swap]
  module

theorem cancel_of_move {A Z : Register (n+3)} (hA : Admissible A)
    (h : bracket (block (n+2) α) A = (2:ℝ) • Z) (m : Move Z (inside X)) :
    Cancel α X := by
  obtain ⟨B,hB,k⟩ := m
  refine ⟨A,-B,hA,by rw [conjTranspose_neg,hB],?_⟩
  rw [h,back_neg,front_neg,neg_sub_neg,← neg_sub,← k]
  module

theorem Cancel.nonneg (hx : Cancel α X)
    (ha : α ∈ Icc 0 (1/2:ℝ)) (hz : densityE α = 0)
    {v : ℝ} (low : 0 ≤ X + v • 1) : 0 ≤ v := by
  by_contra! hv
  obtain ⟨A,B,hA,hB,h⟩ := hx
  apply hz.symm.not_lt
  refine positive_of_margin (μ := -v) ha hA hB (by linarith) ?_
  rw [h]
  apply smul_le_smul_of_nonneg_left _ (by norm_num)
  have t : (-v) • (1 : Register (n+1)) ≤ X := by
    rw [neg_smul]
    exact neg_le_iff_add_nonneg.mpr low
  simpa only [inside,back_smul,front_smul,back_one,front_one] using front_mono (back_mono t)

theorem block_cancel (n : ℕ) (α : ℝ) :
    Cancel α (block (n+2) α * block (n+2) α - α^2 • 1) := by
  obtain ⟨B,hB,t⟩ := certificate n α
  refine ⟨_,B,core_ok (n+1) α,hB,?_⟩
  simpa only [inside,back_sub,front_sub,back_smul,front_smul,back_one,front_one] using t

end
end Theory.KitaevBlock.Closure
