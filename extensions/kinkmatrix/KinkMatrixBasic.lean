import KinkWindowTest

/-!
# Integer matrices with binary row and column indices
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}

abbrev ZM (n m : ℕ) := Cube n → Cube m → ℤ

noncomputable def total : ∀ n, (Cube n → ℤ) → ℤ
  | 0, x => x ()
  | n+1, x => total n (x ∘ Sum.inl) + total n (x ∘ Sum.inr)

noncomputable def every : ∀ n, (Cube n → Bool) → Bool
  | 0, x => x ()
  | n+1, x => every n (x ∘ Sum.inl) && every n (x ∘ Sum.inr)

theorem total_eq (x : Cube n → ℤ) : total n x = ∑ z, x z := by
  induction n with
  | zero =>
    change Unit → ℤ at x
    change x () = ∑ z : Unit, x z
    simp
  | succ n ih =>
    rw [total,ih,ih]
    change Cube n ⊕ Cube n → ℤ at x
    exact (Fintype.sum_sum_type x).symm

theorem each {f : Cube n → Bool} (h : every n f = true) (x : Cube n) : f x = true := by
  induction n with
  | zero => cases x; exact h
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    cases x with
    | inl x => exact ih h.1 x
    | inr x => exact ih h.2 x

def prod (A : ZM n k) (B : ZM k m) : ZM n m :=
  fun x y => total k (fun z => A x z * B z y)

def flip (A : ZM n k) : ZM k n := fun i j => A j i

def mat (A : ZM n m) : Matrix (Cube n) (Cube m) ℝ := fun i j => A i j

def put (A : ZM n m) (x : V m) : V n := mat A *ᵥ x

def bil (x : V n) (A : ZM n m) (y : V m) := x ⬝ᵥ put A y

theorem mat_prod (A : ZM n k) (B : ZM k m) : mat (prod A B) = mat A * mat B := by
  ext x y
  simp only [mat,prod,total_eq,Int.cast_sum,Int.cast_mul,Matrix.mul_apply]

theorem mul (A : ZM n k) (B : ZM k m) (v : V m) :
    put (prod A B) v = put A (put B v) := by
  rw [put,mat_prod,← mulVec_mulVec]
  rfl

theorem turn (A : ZM n m) (x : V m) (y : V n) :
    bil x (flip A) y = put A x ⬝ᵥ y := by
  change x ⬝ᵥ ((mat A)ᵀ *ᵥ y) = (mat A *ᵥ x) ⬝ᵥ y
  rw [mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,dotProduct_comm]

def sandwich (A : ZM k n) (Q : ZM k k) (B : ZM k n) : ZM n n :=
  prod (flip A) (prod Q B)

theorem compress (A : ZM k n) (Q : ZM k k) (B : ZM k n) (x y : V n) :
    bil x (sandwich A Q B) y = bil (put A x) Q (put B y) := by
  rw [sandwich,bil,mul,mul]
  exact turn _ _ _

def same (A B : ZM n m) : Bool :=
  every n (fun x => every m (fun y => A x y == B x y))

theorem eq_of {A B : ZM n m} (h : same A B = true) : A = B := by
  funext x y
  exact eq_of_beq (each (each h x) y)

end
end Theory.KitaevCut.KinkMatrix
