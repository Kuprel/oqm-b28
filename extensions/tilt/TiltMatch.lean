import TiltBulk

/-!
# The parameter shift that matches the two nonconstant coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Tilt
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open Surface Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {m n d : ℕ} {a b l h c r s t u z α β : ℝ}

def scale (n : ℕ) (α : ℝ) := 1 + (1-α)/((n:ℝ)+1)

def shifted (n : ℕ) (α : ℝ) := α / scale n α

theorem scale_ge (n : ℕ) (ha : α ≤ 1/2) : 1 ≤ scale n α := by
  have hp : 0 ≤ 1-α := by linarith
  unfold scale
  exact le_add_of_nonneg_right (by positivity)

theorem shifted_mem (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    shifted n α ∈ Icc (0:ℝ) (1/2) := by
  have h := scale_ge n ha.2
  exact ⟨div_nonneg ha.1 (by linarith), (div_le_self ha.1 h).trans ha.2⟩

theorem matching (n : ℕ) (hs : scale n α ≠ 0) :
    report n α = (((n:ℝ)+1)*scale n α^2) • band n (shifted n α) +
       (α^2 - (1-α)^2/((n:ℝ)+1)) • (1 : Register (n+3)) := by
  have hs1 : scale n α * shifted n α = α := mul_div_cancel₀ _ hs
  have hs2 : scale n α * (1-shifted n α) = (1-α)*((n:ℝ)+2)/((n:ℝ)+1) := by
    rw [mul_sub,mul_one,hs1,scale]
    field_simp
    ring
  have h0 : ((n:ℝ)+1)*scale n α^2*((1-shifted n α)^2+(shifted n α)^2) +
      (α^2-(1-α)^2/((n:ℝ)+1)) = ((n:ℝ)+3)*(1-α)^2 + ((n:ℝ)+2)*α^2 := by
    rw [mul_add,mul_assoc ((n:ℝ)+1) (scale n α^2),← mul_pow,hs2,
      mul_assoc ((n:ℝ)+1) (scale n α^2),← mul_pow,hs1]
    field_simp
    ring
  have h1 : ((n:ℝ)+1)*scale n α^2*(2*shifted n α*(1-shifted n α)) =
      2*α*(1-α)*((n:ℝ)+2) := by
    calc
      _ = 2*(scale n α*shifted n α)*(scale n α*(1-shifted n α))*((n:ℝ)+1) := by ring
      _ = _ := by rw [hs1,hs2]; field_simp
  have h2 : ((n:ℝ)+1)*scale n α^2*(2*(shifted n α)^2) =
      2*α^2*((n:ℝ)+1) := by
    rw [show ((n:ℝ)+1)*scale n α^2*(2*(shifted n α)^2) =
        2*(scale n α*shifted n α)^2*((n:ℝ)+1) by ring,hs1]
  rw [report,band,← h0,← h1,← h2]
  module

theorem cut_shift (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    2*cutE α (n+3) ≤ 2*((n:ℝ)+1)*scale n α^2*densityE (shifted n α) +
      α^2 - (1-α)^2/((n:ℝ)+1) := by
  have hp : 0 < scale n α := lt_of_lt_of_le zero_lt_one (scale_ge n ha.2)
  obtain ⟨B,hB,h⟩ := move_square n α
  rw [matching n hp.ne',sub_eq_iff_eq_add] at h
  have low : (2*cutE α (n+3) - (α^2-(1-α)^2/((n:ℝ)+1))) • (1 : Register (n+3)) ≤
      (((n:ℝ)+1)*scale n α^2) • band n (shifted n α) + (back B 1 - front 1 B) := by
    rw [sub_smul,sub_le_iff_le_add]
    apply (block_floor (n+2) α).trans
    rw [← lineSq,h]
    exact le_of_eq (by abel)
  have hi := bulk n hB (shifted_mem n ha) (by positivity) low
  linarith only [hi]

end
end Theory.KitaevBlock.Tilt
