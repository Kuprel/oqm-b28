import CrossEnds

/-! # A padded admissible operator connecting the endpoints -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Interference
open Closure Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


theorem odd_prod {P X b : Register n}
    (hX : P*X = X*P) (hb : P*b = -(b*P)) :
    P*((1+X)*b) = -(((1+X)*b)*P) := by
  rw [← mul_assoc,mul_add,hX,mul_one,← show (1+X)*P = P + X*P by rw [add_mul,one_mul],
    mul_assoc,hb,mul_neg,mul_assoc]

theorem pull_prod {P X : Register n} (hX : P*X = X*P) (b : Register n) :
    bracket P ((1+X)*b) = (1+X)*bracket P b := by
  rw [bracket,bracket,← mul_assoc,mul_add,hX,mul_one,
    ← show (1+X)*P = P + X*P by rw [add_mul,one_mul],mul_assoc,mul_assoc,mul_add]

def test (n : ℕ) :=
  witness (head (n+2)) (tailX n) (pairL (n+1)) (zR n)

theorem test_star (n : ℕ) : (test n)ᴴ = test n := by
  have h : (tailX n)ᴴ = tailX n := b_herm _
  simp only [test,witness,conjTranspose_add,conjTranspose_mul,h,pair_star,z_star,
    head_star,add_mul,one_mul,head_z_comm,tail_pair_comm]

theorem test_odd (n : ℕ) : Surface.Odd (test n) := by
  have h : Surface.Odd (tailX n) := parity_odd _ _ sx_sz
  have k : parity (n+3) * zR n = zR n * parity (n+3) := by
    rw [zR,parity_back,back_mul,back_mul,parity_z,mul_one,one_mul]
  rw [Surface.Odd,test,witness,mul_add,add_mul _ _ (parity _),odd_prod (parity_pair _) h,
    odd_prod k (odd_head _),neg_add]

theorem test_ok (n : ℕ) : Admissible (pad (test n)) := pad_ok (test_star n) (test_odd n)

theorem head_test (n : ℕ) : bracket (head (n+2)) (test n) = (2:ℝ) • (1 + zR n) := by
  rw [test,witness,bracket_swap,bracket_add,bracket_swap _ (head _),bracket_swap _ (head _),
    pull_prod (head_pair_comm _),bracket_zero (ends_anti _),mul_zero,zero_add,
    pull_prod (head_z_comm _),bracket,head_sq,mul_add,mul_one,two_smul]

theorem prior_test (n : ℕ) : bracket (prior (n+2)) (test n) =
    (2:ℝ) • ((1 + pairL (n+1)) * lastFlip n) := by
  have h : bracket (prior (n+2)) (head (n+2)) = 0 := by
    rw [bracket_swap,prior_front,head_anti]
  rw [test,witness,bracket_swap,bracket_add,bracket_swap _ (prior _),bracket_swap _ (prior _),
    pull_prod (prior_pair_comm _),prior_tail,mul_smul_comm,
    pull_prod (prior_z_comm _),h,mul_zero,add_zero]

end
end Theory.KitaevBlock.Interference
