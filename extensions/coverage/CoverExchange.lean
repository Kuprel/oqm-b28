import CoverFlip

/-!
# A flip commutes with moves controlled at all other sites
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def board (A B C D : Mat n) : Mat (n+1) :=
  (fromBlocks A B C D : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

theorem block_exchange {Y A B C D : Mat n}
    (ha : Y*A=A*Y) (hb : Y*B=B*Y) (hc : Y*C=C*Y) (hd : Y*D=D*Y) :
    twin Y * board A B C D = board A B C D * twin Y := by
  have h := fromBlocks_multiply Y (0 : Mat n) 0 Y A B C D
  have g := fromBlocks_multiply A B C D Y (0 : Mat n) 0 Y
  simp only [zero_mul,mul_zero,zero_add,add_zero,ha,hb,hc,hd] at h g
  exact h.trans g.symm

theorem first_exchange (A : Mat n) :
    T (n+1) * twin A = twin A * T (n+1) := by
  have h : A*1=1*A := by rw [one_mul,mul_one]
  have g : A*0=0*A := by rw [zero_mul,mul_zero]
  exact (block_exchange g h h g).symm

theorem lift_exchange {A B : Mat n} (h : A * B = B * A) :
    twin A * twin B = twin B * twin A := by
  have g : A*0=0*A := by rw [zero_mul,mul_zero]
  exact block_exchange h g g h

theorem with_first (n j : ℕ) : flipAt n j * T n = T n * flipAt n j := by
  cases n with
  | zero => rfl
  | succ n =>
    cases j with
    | zero => rfl
    | succ j => exact (first_exchange _).symm

theorem with_both (n j : ℕ) : flipAt n j * J n = J n * flipAt n j := by
  cases n with
  | zero => rfl
  | succ n =>
    cases j with
    | zero =>
      have h := fromBlocks_multiply (0 : Mat n) (1 : Mat n) (1 : Mat n) 0 0 (T n) (T n) 0
      have g := fromBlocks_multiply (0 : Mat n) (T n) (T n) 0 0 (1 : Mat n) (1 : Mat n) 0
      simp only [zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one] at h g
      exact h.trans g.symm
    | succ j =>
      have g : flipAt n j*0=0*flipAt n j := by rw [zero_mul,mul_zero]
      exact block_exchange g (with_first _ _) (with_first _ _) g

theorem with_still (n j : ℕ) :
    flipAt (n+1) (j+1) * still n = still n * flipAt (n+1) (j+1) := by
  have g : flipAt n j*0=0*flipAt n j := by rw [zero_mul,mul_zero]
  have h : flipAt n j*((4:ℝ) • (1 : Mat n))=((4:ℝ) • (1 : Mat n))*flipAt n j := by
    rw [Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
  have h' : flipAt n j*((4:ℝ) • J n)=((4:ℝ) • J n)*flipAt n j := by
    rw [Matrix.mul_smul,Matrix.smul_mul,with_both]
  exact block_exchange h g g h'

theorem with_active (n j : ℕ) :
    flipAt (n+1) (j+1) * active n = active n * flipAt (n+1) (j+1) := by
  have g : flipAt n j*0=0*flipAt n j := by rw [zero_mul,mul_zero]
  have h : flipAt n j*((4:ℝ) • (1 : Mat n))=((4:ℝ) • (1 : Mat n))*flipAt n j := by
    rw [Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
  have h' : flipAt n j*((2:ℝ) • T n)=((2:ℝ) • T n)*flipAt n j := by
    rw [Matrix.mul_smul,Matrix.smul_mul,with_first]
  exact block_exchange h h' h' g

end
end Theory.KitaevCut.Cover
