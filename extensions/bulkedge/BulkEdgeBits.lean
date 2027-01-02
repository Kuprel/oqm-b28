import BulkEdgeMonomial

/-! Write each part of the boundary test as a single Majorana or a product of three. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Theory.KitaevBlock.BulkEdge
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Bulk Surface Closure Interference _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
theorem head_beta (n : ℕ) : head n = b (0 : Fin (n+1)) := by
  rw [b,major_zero,head]

theorem sigma_yz : (-Complex.I) • (σy * σz) = σx := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
    Qubit.σx, Qubit.σz, Qubit.σy]

theorem sigma_yx : Complex.I • (σy * σx) = σz := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
    Qubit.σx, Qubit.σz, Qubit.σy]

theorem left_pair (n : ℕ) :
    pairL n = (-Complex.I) •
      (c (0 : Fin (n+2)) * b (0 : Fin (n+1)).succ) := by
  rw [c,b,major_zero,major_succ,major_zero,front_mul,one_mul,← front_scale_first,sigma_yz]
  rfl

theorem right_z (n : ℕ) :
    zR n = Complex.I • (c (Fin.last (n+1)).castSucc * b (Fin.last (n+1)).castSucc) := by
  rw [c,b,major_cast,major_cast,back_mul,one_mul,← back_smul,major_last,major_last,back_mul,
    parity_sq]
  have eq : Complex.I • back (1 : Register (n+1)) (σy * σx) =
      back (1 : Register (n+1)) (Complex.I • (σy * σx)) := by
    ext i j
    simp only [back_apply,Matrix.smul_apply,mul_smul_comm]
  rw [eq,sigma_yx]
  rfl

theorem pad_single (x : Fin (n+1)) :
    pad (b x) = b x.castSucc.succ := by
  rw [b,pad,b,major_succ,major_cast]

theorem pad_three (r : ℂ) (x y z : Fin (n+1)) :
    pad (three r x y z) =
      three r x.castSucc.succ y.castSucc.succ z.castSucc.succ := by
  simp only [pad,three,c,b,major_succ,major_cast,front_mul,back_mul,sz_sq,one_mul,
    back_smul,front_smul]

theorem pad_herm {A : Register (n+1)} (h : Aᴴ = A) : (pad A)ᴴ = pad A := by
  rw [pad,front_star,back_star,h,sz_herm,conjTranspose_one]

theorem pad_square {A : Register (n+1)} (h : A*A = 1) : pad A * pad A = 1 := by
  rw [pad,front_mul,back_mul,h,sz_sq,one_mul,back_one,front_one]

theorem sparse_product {A B : Register (n+1)} (hs : Aᴴ = A) (ht : Bᴴ = B)
    (h : A*A = 1) (k : B*B = 1) (hc : B*A = A*B)
    (r : ℂ) (x y z : Fin (n+1)) (e : A*B = three r x y z) :
    Sparse (pad (A*B)) 3 := by
  have u := pad_herm (show (A*B)ᴴ = A*B by rw [conjTranspose_mul,hs,ht,hc])
  have v := pad_square (show A*B*(A*B) = 1 by
    rw [← mul_assoc,mul_assoc A B A,hc,← mul_assoc,h,one_mul,k])
  rw [e,pad_three] at u v ⊢
  exact sparse_triple _ _ _ _ u v

theorem sparse_left (n : ℕ) : Sparse (pad (pairL (n+1)*tailX n)) 3 := by
  apply sparse_product (pair_star _) (b_herm _) (Interference.pair_sq _) (b_sq _)
    (tail_pair_comm _) (-Complex.I) (0 : Fin (n+3)) (0 : Fin (n+2)).succ (Fin.last (n+2))
  rw [left_pair,smul_mul_assoc]
  rfl

theorem sparse_right (n : ℕ) : Sparse (pad (zR n*head (n+2))) 3 := by
  apply sparse_product (z_star _) (head_star _) (z_sq _) (head_sq _)
    (head_z_comm _) Complex.I (Fin.last (n+1)).castSucc (Fin.last (n+1)).castSucc (0 : Fin (n+3))
  rw [right_z,head_beta,smul_mul_assoc]
  rfl

end
end Theory.KitaevBlock.BulkEdge
