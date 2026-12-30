import SurfaceEnd

/-!
# An exact certificate from the open charge on N sites

The square of the open charge minus α² is half the bracket of the
enlarged charge with an admissible operator, up to a telescoping difference.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevBlock.Surface
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}

theorem move_z (n : ℕ) :
    Move (front σz (1 : Register (n+4))) (inside (front σz (1 : Register (n+2)))) := by
  refine ⟨front σz (1 : Register (n+3)),by rw [front_star,sz_herm,conjTranspose_one],?_⟩
  simp only [inside,← front_back,back_one]

theorem move_pair (n : ℕ) :
    Move (front 1 (front 1 (pairR (n+1)))) (inside (pairL (n+1))) :=
  ((pair_move (n+1)).step (by simp only [pairR,back_star,sx_herm,conjTranspose_one])).left

theorem move_triple (n : ℕ) :
    Move (front 1 (front 1 (tripleR n))) (inside (tripleL n)) :=
  ((triple_move n).step (by simp only [tripleR,back_star,sz_herm,sx_herm,conjTranspose_one])).left

theorem core_square (n : ℕ) (α : ℝ) :
    bracket (block (n+2) α) (testCore (n+1) α) =
      (2:ℝ) • (block (n+2) α * block (n+2) α) -
      α • bracket (block (n+2) α) (front 1 (head (n+1))) := by
  rw [core_sub,bracket,bracket,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
    smul_add,two_smul]
  abel

/-- The common factor two on the boundary term is convenient for the witness test. -/
theorem certificate (n : ℕ) (α : ℝ) :
    ∃ B : Register (n+4), Bᴴ = B ∧
      bracket (block (n+4) α) (pad (testCore (n+1) α)) +
        (2:ℝ) • (back B 1 - front 1 B) =
      (2:ℝ) • (inside (block (n+2) α * block (n+2) α) -
        α^2 • (1 : Register (n+5))) := by
  have h := (((move_z n).scale (2*(1-α))).add ((move_pair n).scale (2*(1-α)))).add
      ((move_triple n).scale (2*α))
  obtain ⟨W,hW,hw⟩ := h
  refine ⟨(-α/2) • W, by rw [conjTranspose_smul,star_trivial,hW],?_⟩
  rw [back_smul,front_smul,← smul_sub,← hw,
    pad_bracket (core_odd _ _),core_head,core_prior,← front_back 1 σx,far_term,
    core_square,near_term]
  simp only [inside,back_add,back_sub,back_smul,front_add,front_sub,front_smul,back_one,front_one]
  module

end
end Theory.KitaevBlock.Surface
