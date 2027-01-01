import MarkedOverlapMean

/-! A variable link between neighboring fields in a signed cut. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakBond
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap


def link (t h : ℝ) (n i : ℕ) : Mat n := D t n + (1-h) • skip n i

theorem full (t : ℝ) (n i : ℕ) : link t 1 n i = D t n := by simp [link]

theorem skip_symm (n i : ℕ) : (skip n i)ᵀ = skip n i := by
  induction n generalizing i with
  | zero => simp [skip]
  | succ n ih =>
    cases i with
    | zero =>
      change (fromBlocks (T n) 0 0 (T n))ᵀ = fromBlocks (T n) 0 0 (T n)
      rw [fromBlocks_transpose,(site zero_lt_one n).tsym,transpose_zero]
    | succ i =>
      change (fromBlocks (skip n i) 0 0 (-skip n i))ᵀ = fromBlocks (skip n i) 0 0 (-skip n i)
      rw [fromBlocks_transpose,transpose_neg,ih,transpose_zero]

theorem skip_square (n i : ℕ) : skip n i * skip n i = 1 := by
  induction n generalizing i with
  | zero => simp [skip]
  | succ n ih =>
    cases i with
    | zero =>
      change (fromBlocks (T n) 0 0 (T n)) * fromBlocks (T n) 0 0 (T n) = 1
      rw [fromBlocks_multiply]
      simp [(site zero_lt_one n).tsq,fromBlocks_one]
    | succ i =>
      change (fromBlocks (skip n i) 0 0 (-skip n i)) *
        fromBlocks (skip n i) 0 0 (-skip n i) = 1
      rw [fromBlocks_multiply]
      simp [ih,fromBlocks_one]

theorem skip_vac (n i : ℕ) (x : Cube n) : 0 ≤ skip n i (vac n) x := by
  induction n generalizing i with
  | zero => exact (site zero_lt_one 0).tpos (vac 0) x
  | succ n ih =>
    change Cube n ⊕ Cube n at x
    cases i with
    | zero =>
      cases x with
      | inl a => exact (site zero_lt_one n).tpos (vac n) a
      | inr => exact le_rfl
    | succ i =>
      cases x with
      | inl a => exact ih i a
      | inr => exact le_rfl

theorem front (t h : ℝ) (n : ℕ) : link t h (n+1) 0 =
    fromBlocks (changeField t (1-h) n 0) (t • 1) (t • 1) (-changeField t (1+h) n 0) := by
  change P t 1 (D t n) (T n) + (1-h) • (fromBlocks (T n) 0 0 (T n) :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) = _
  rw [P,fromBlocks_smul,fromBlocks_add,changeField,changeField,OneField.first]
  simp only [one_mul,smul_zero,add_zero]
  congr 1
  module

theorem behind (t h : ℝ) (n i : ℕ) :
    link t h (n+1) (i+1) = P t 1 (link t h n i) (T n) := by
  change P t 1 (D t n) (T n) + (1-h) • (fromBlocks (skip n i) 0 0 (-(skip n i)) :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) = _
  rw [P,P,fromBlocks_smul,fromBlocks_add,link]
  congr 1 <;> module

theorem front_square (t h : ℝ) (n : ℕ) :
    let A := changeField t (1-h) n 0
    let B := changeField t (1+h) n 0
    link t h (n+1) 0 * link t h (n+1) 0 =
      fromBlocks (A*A+t^2 • 1) ((-2*t*h) • T n) ((-2*t*h) • T n) (B*B+t^2 • 1) := by
  dsimp only
  rw [front]
  erw [fromBlocks_multiply]
  congr 1 <;> simp only [changeField,OneField.first,smul_mul_assoc,mul_smul_comm,mul_one,
    one_mul,smul_smul,neg_mul_neg] <;> module

end
end Theory.KitaevCut.WeakBond
