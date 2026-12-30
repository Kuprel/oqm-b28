import CrossAlgebra

/-! # End matrices on the interval and the periodic link -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Interference
open Closure Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


def lastFlip (n : ℕ) := back (1 : Register (n+2)) σx

theorem ends_anti (n : ℕ) :
    head (n+2) * tailX n = -(tailX n * head (n+2)) := by
  have h := odd_head (n+1)
  unfold Surface.Odd at h
  rw [head_back,tailX,b,major_last,back_mul,back_mul,h,back_neg,neg_neg,one_mul,mul_one]

theorem first_product (n : ℕ) :
    zLast (n+2)*turn n = head (n+2)*tailX n := by
  rw [← (link_head n).2,turn,← mul_assoc,mul_assoc _ (link n) (link n),link_sq,mul_one]

theorem second_product (n : ℕ) :
    turn n*zLast (n+2) = tailX n*head (n+2) := by
  rw [← (link_head n).1,turn,← tailX_comm,← mul_assoc,mul_assoc _ (link n) (link n),link_sq,mul_one]

theorem pair_star (n : ℕ) : (pairL n)ᴴ = pairL n := by
  rw [pairL,front_star,sx_herm,head_star]

theorem pair_sq (n : ℕ) : pairL n * pairL n = 1 := by
  rw [pairL,front_mul,sx_sq,head_sq,front_one]

theorem z_star (n : ℕ) : (zR n)ᴴ = zR n := by
  rw [zR,back_star,zLast,back_star,sz_herm,conjTranspose_one,conjTranspose_one]

theorem z_sq (n : ℕ) : zR n * zR n = 1 := by
  rw [zR,back_mul,zLast,back_mul,sz_sq,one_mul,back_one,one_mul,back_one]

theorem end_disjoint (n : ℕ) :
    zR (n+1)*pairL (n+2) = pairL (n+2)*zR (n+1) := by
  rw [zR,pair_left,pair_left,zLast,back_mul,back_mul,back_mul,back_mul]
  simp only [one_mul,mul_one]

theorem parity_pair (n : ℕ) :
    parity (n+2) * pairL n = pairL n * parity (n+2) := by
  have h := odd_head n
  unfold Surface.Odd at h
  rw [pairL,parity_front,front_mul,front_mul,h,sx_sz,front_neg,neg_front]

theorem parity_z (n : ℕ) :
    parity (n+1) * zLast n = zLast n * parity (n+1) := by
  rw [parity_back,zLast,back_mul,back_mul,one_mul,mul_one]

theorem head_pair_comm (n : ℕ) :
    head (n+1)*pairL n = pairL n*head (n+1) := by
  rw [pairL,show head (n+1) = front σx (1 : Register (n+1)) from rfl,
    front_mul,front_mul,one_mul,mul_one]

theorem head_z_comm (n : ℕ) :
    head (n+2)*zR n = zR n*head (n+2) := by
  rw [head_back,head_back,zR,zLast,back_mul,back_mul,back_mul,back_mul]
  simp only [one_mul,mul_one]

theorem tail_pair_comm (n : ℕ) :
    tailX n * pairL (n+1) = pairL (n+1)*tailX n := by
  rw [tailX,b,major_last,pair_left,back_mul,back_mul,parity_pair,mul_one,one_mul]

theorem prior_pair_comm (n : ℕ) :
    prior (n+2) * pairL (n+1) = pairL (n+1)*prior (n+2) := by
  rw [prior,pair_left,back_mul,back_mul,parity_pair]

theorem prior_z_comm (n : ℕ) :
    prior (n+2) * zR n = zR n*prior (n+2) := by
  rw [prior,zR,back_mul,back_mul,parity_z]

theorem prior_tail (n : ℕ) :
    bracket (prior (n+2)) (tailX n) = (2:ℝ) • lastFlip n := by
  rw [bracket,prior,tailX,b,major_last,back_mul,back_mul,parity_sq,mul_one,one_mul,
    two_smul,lastFlip]

end
end Theory.KitaevBlock.Interference
