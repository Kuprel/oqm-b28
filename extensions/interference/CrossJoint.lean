import CrossTrial
import CrossControl

/-! # Both end corrections in one congruence -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Interference
open Closure Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


def direction (n : ℕ) := zLast (n+2) + turn n

theorem direction_star (n : ℕ) : (direction n)ᴴ = direction n := by
  rw [direction,conjTranspose_add,turn_star,zLast,back_star,conjTranspose_one,sz_herm]

theorem direction_sq (n : ℕ) : direction n * direction n = (2:ℝ) • 1 := by
  have h : zLast (n+2) * zLast (n+2) = 1 := by
    rw [zLast,back_mul,one_mul,sz_sq,back_one]
  simp only [direction,add_mul,mul_add,h,turn_sq,first_product,second_product,ends_anti,two_smul]
  abel

theorem direction_mix (n : ℕ) (α : ℝ) :
    bracket (bracket (block (n+2) α) (link n)) (direction n) =
      (8*(1-α)) • 1 + (4*α) • (pairL (n+1) + zR n) := by
  rw [direction,bracket_swap,bracket_add,bracket_swap (zLast _),bracket_swap (turn _),
    mix_last,mix_turn]
  module

theorem opposite (n : ℕ) (α : ℝ) :
    turn n * (block (n+2) α * block (n+2) α) * turn n =
      head (n+2) * (block (n+2) α * block (n+2) α) * head (n+2) := by
  rw [square_conj (turn_sq _),turn_charge,neg_mul_neg,← square_conj (head_sq _)]

theorem direction_cost (n : ℕ) (α : ℝ) :
    direction n * (block (n+2) α * block (n+2) α) * direction n =
      (2:ℝ) • (block (n+2) α * block (n+2) α) +
        ((-4*α*(1-α)) • (pairR (n+1) + zL (n+2)) +
          (-4*α^2) • (tripleR n + tripleL n) + mixed n α) := by
  have c := mixed_cost (ends_anti n) (head_sq _) (turn_sq n)
    (first_product n) (second_product n) (opposite n α)
  rw [mixed,← c,direction]
  simp only [add_mul,mul_add,turn_cost,last_cost]
  module

theorem joint {E : ℝ} (hg : ground (n+3) α E) (t : ℝ) :
    0 ≤ (1+2*t^2) • (block (n+2) α * block (n+2) α + (α^2-2*E) • 1) +
      (t^2) • ((-4*α*(1-α)) • (pairR (n+1) + zL (n+2)) +
        (-4*α^2) • (tripleR n + tripleL n) + mixed n α) -
      (α*t) • ((8*(1-α)) • 1 + (4*α) • (pairL (n+1) + zR n)) := by
  obtain ⟨p,m⟩ := both_signs hg
  exact joint_trial (link_sq n) (direction_star n) (direction_sq n)
    (direction_cost n α) (direction_mix n α) p m t

end
end Theory.KitaevBlock.Interference
