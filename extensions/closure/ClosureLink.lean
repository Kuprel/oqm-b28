import ClosureShift
import ClosureTrial

/-!
# The restored link and the two signs of the charge

The final Y Majorana reverses the sign of the open charge and
commutes with the cubic term crossing the seam.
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


def link (n : ℕ) := back (head (n+1)) σz
def tailX (n : ℕ) := b (Fin.last (n+2))
def tailY (n : ℕ) := c (Fin.last (n+2))
def turn (n : ℕ) := link n * tailX n

theorem link_head (n : ℕ) :
    link n * head (n+2) = zLast (n+2) ∧ head (n+2) * link n = zLast (n+2) := by
  simp only [link,head_back (n+1),back_mul,head_sq,mul_one,one_mul,zLast,and_self]

theorem link_sq (n : ℕ) : link n * link n = 1 := by
  rw [link,back_mul,head_sq,sz_sq,back_one]

theorem link_star (n : ℕ) : (link n)ᴴ = link n := by
  rw [link,back_star,head_star,sz_herm]

theorem link_comm (n : ℕ) {W : BitMat} (h : W * σz = -(σz * W)) :
    back (parity (n+2)) W * link n = link n * back (parity (n+2)) W := by
  have a := odd_head (n+1)
  unfold Surface.Odd at a
  rw [link,back_mul,back_mul,a,h,back_neg,neg_back,neg_neg]

theorem tailX_comm (n : ℕ) : tailX n * link n = link n * tailX n := by
  rw [tailX,b,major_last]
  exact link_comm n sx_sz

theorem tailY_comm (n : ℕ) : tailY n * link n = link n * tailY n := by
  rw [tailY,c,major_last]
  exact link_comm n sy_sz

theorem tailY_anti (n : ℕ) (α : ℝ) :
    tailY n * block (n+2) α = -(block (n+2) α * tailY n) := by
  have h := odd_block (n+1) α
  unfold Surface.Odd at h
  simp only [tailY,c,major_last,block_back (n+1),mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc,back_mul,one_mul,mul_one,
    h,back_neg,sx_sy,neg_back,smul_neg,neg_add,neg_neg,(end_commute (n+1)).1,
    (end_commute (n+1)).2]

theorem turn_star (n : ℕ) : (turn n)ᴴ = turn n := by
  have h : (tailX n)ᴴ = tailX n := b_herm _
  rw [turn,conjTranspose_mul,h,link_star,tailX_comm]

theorem turn_sq (n : ℕ) : turn n * turn n = 1 := by
  have h : tailX n * tailX n = 1 := b_sq _
  rw [turn,← mul_assoc,mul_assoc (link _),tailX_comm,← mul_assoc,link_sq,one_mul,h]

theorem turn_product (n : ℕ) :
    head (n+2) * turn n = Complex.I • tailY n := by
  have h : σz * σx = Complex.I • σy := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,σx,σz,σy]
  rw [turn,← mul_assoc,(link_head n).2,tailX,tailY,b,c,major_last,major_last,
    zLast,back_mul,one_mul,h]
  ext
  simp only [back_apply,Matrix.smul_apply,mul_smul_comm]

theorem both_signs {E : ℝ} (hg : ground (n+3) α E) :
    0 ≤ (block (n+2) α + α • link n)*(block (n+2) α + α • link n) - (2*E) • 1 ∧
    0 ≤ (block (n+2) α - α • link n)*(block (n+2) α - α • link n) - (2*E) • 1 := by
  suffices h : 0 ≤ (block (n+2) α + α • link n)*(block (n+2) α + α • link n) - (2*E) • 1 from
    ⟨h,negate_link (c_herm _) (c_sq _) (tailY_anti n α) (tailY_comm n) h⟩
  have a : E • (1 : Register (n+3)) ≤ (1/2 : ℝ) • (charge (n+3) α * charge (n+3) α) := by
    rw [← sub_nonneg,nonneg_iff_posSemidef,← Complex.coe_smul,← Complex.coe_smul]
    push_cast
    simpa only [hamiltonian,sq] using hg.1
  have g := smul_le_smul_of_nonneg_left a (show (0:ℝ) ≤ 2 by norm_num)
  rw [sub_nonneg]
  rwa [smul_smul,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,
    ← periodic_eq,periodic,cut_eq] at g

end
end Theory.KitaevBlock.Closure
