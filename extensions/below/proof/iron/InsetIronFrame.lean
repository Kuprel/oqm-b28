import InsetIronProduct
import InsetVaultTest

/-!
# Reading an ordered matrix

The numerical checks use consecutive labels. A frame identifies all
of them with a given finite type. Product frames use the last index as
the rapidly varying coordinate.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Finset Matrix Ends

structure Frame (I : Type) [Fintype I] where
  n : ℕ
  val : I → ℕ
  bound : ∀ i, val i < n
  inj : Function.Injective val
  card : Fintype.card I = n

namespace Frame
variable {I J : Type} [Fintype I] [Fintype J]

def ord (n : ℕ) : Frame (Fin n) := ⟨n,Fin.val,Fin.isLt,Fin.val_injective,Fintype.card_fin n⟩

def single : Frame Unit := ⟨1,fun _ => 0,fun _ => Nat.zero_lt_one,fun x y _ =>
  Subsingleton.elim x y,Fintype.card_unique⟩

def bit : Frame Bool where
  n := 2
  val d := if d then 1 else 0
  bound := by decide
  inj := by intro i j; cases i <;> cases j <;> simp
  card := Fintype.card_bool

theorem quotient {i j m : ℕ} (h : j < m) : (i*m+j)/m = i := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,add_zero]

def times (p : Frame I) (q : Frame J) : Frame (I × J) where
  n := p.n*q.n
  val x := p.val x.1*q.n + q.val x.2
  bound x := Board.comp_index (p.bound _) (q.bound _)
  inj := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    apply Prod.ext
    · apply p.inj
      simpa only [quotient (q.bound j),quotient (q.bound l)] using congrArg (· / q.n) he
    · apply q.inj
      simpa only [Nat.mul_add_mod_of_lt (q.bound j),Nat.mul_add_mod_of_lt (q.bound l)] using
        congrArg (· % q.n) he
  card := by rw [Fintype.card_prod,p.card,q.card]

def plus (p : Frame I) (q : Frame J) : Frame (I ⊕ J) where
  n := p.n+q.n
  val := Sum.elim p.val (fun j => p.n + q.val j)
  bound := by
    rintro (i|j) <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · have := p.bound i; omega
    · have := q.bound j; omega
  inj := by
    rintro (i|j) (k|l) h <;> simp only [Sum.elim_inl,Sum.elim_inr] at h
    · exact congrArg Sum.inl (p.inj h)
    · have := p.bound i; omega
    · have := p.bound k; omega
    · exact congrArg Sum.inr (q.inj (add_left_cancel h))
  card := by rw [Fintype.card_sum,p.card,q.card]

def extra (p : Frame I) : Frame (Basis.Extra I) := single.plus (bit.times p)

theorem sum (p : Frame I) {R : Type} [AddCommMonoid R] (f : ℕ → R) :
    ∑ i, f (p.val i) = ∑ k ∈ range p.n, f k := by
  rw [← Fin.sum_univ_eq_sum_range]
  let g : I → Fin p.n := fun i => ⟨p.val i,p.bound i⟩
  exact Fintype.sum_bijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun _ _ h => p.inj (congrArg Fin.val h),p.card.trans (Fintype.card_fin _).symm⟩) _ _ (fun _ => rfl)

end Frame

noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def Board.mat (A : Board) (p : Frame I) (q : Frame J) (u : ℕ) :=
  Matrix.of fun i j => (A.cell (p.val i) (q.val j):ℝ)/u

theorem Board.product (A B : Board) (p : Frame I) (r : Frame K) (q : Frame J) (u v : ℕ) :
    (prod r.n A B).mat p q (u*v) = A.mat p r u * B.mat r q v := by
  ext i j
  simp only [mat,prod,mix,Matrix.of_apply,Guard.total_eq,Int.cast_sum,Int.cast_mul,Nat.cast_mul,
    Matrix.mul_apply,div_mul_div_comm,← Finset.sum_div]
  rw [← r.sum]

theorem Board.t_product (A B : Board) (p : Frame I) (r : Frame K) (q : Frame J) (u v : ℕ) :
    (tProd r.n A B).mat p q (u*v) = (A.mat r p u)ᵀ * B.mat r q v := by
  ext i j
  simp only [mat,tProd,mix,Matrix.of_apply,Guard.total_eq,Int.cast_sum,Int.cast_mul,Nat.cast_mul,
    Matrix.mul_apply,Matrix.transpose_apply,div_mul_div_comm,← Finset.sum_div]
  rw [← r.sum]

end
end Theory.KitaevCut.Inset.Machine.Iron
