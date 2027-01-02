import BondBalanceRotate

/-! The skew matrix reverses the separated charge and preserves the bond. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.BondBalance
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open Turn MarkedOverlap WeakBond Splice WeakArm
open scoped Topology Real
noncomputable section

variable {n i j m : ℕ} {t a r s p h q d : ℝ} {u v w : V n} {K c b : ℝ}
theorem commute (n i : ℕ) : rot n i * skip n i = skip n i * rot n i := by
  induction n generalizing i with
  | zero => simp [rot]
  | succ n ih =>
    cases i with
    | zero =>
      suffices goal : fromBlocks 0 1 (-1) 0 * fromBlocks (T n) 0 0 (T n) =
        (fromBlocks (T n) 0 0 (T n) * fromBlocks 0 1 (-1) 0 :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) by exact goal
      rw [fromBlocks_multiply,fromBlocks_multiply]
      simp
    | succ i =>
      suffices goal : fromBlocks (rot n i) 0 0 (-rot n i) * fromBlocks (skip n i) 0 0 (-skip n i) =
        (fromBlocks (skip n i) 0 0 (-skip n i) * fromBlocks (rot n i) 0 0 (-rot n i) :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) by exact goal
      rw [fromBlocks_multiply,fromBlocks_multiply]
      simp [ih]

theorem reverse_T (n i : ℕ) : rot n i * T n = -(T n * rot n i) := by
  induction n generalizing i with
  | zero => simp [rot]
  | succ n ih =>
    cases i with
    | zero =>
      suffices goal : fromBlocks 0 1 (-1) 0 * fromBlocks 0 1 1 0 =
        -(fromBlocks 0 1 1 0 * fromBlocks 0 1 (-1) 0 :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) by exact goal
      rw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_neg]
      simp
    | succ i =>
      suffices goal : fromBlocks (rot n i) 0 0 (-rot n i) * fromBlocks 0 1 1 0 =
        -(fromBlocks 0 1 1 0 * fromBlocks (rot n i) 0 0 (-rot n i) :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) by exact goal
      rw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_neg]
      simp

theorem reverse (t : ℝ) (n i : ℕ) :
    rot n i * link t 0 n i = -(link t 0 n i * rot n i) := by
  induction n generalizing i with
  | zero => simp [rot]
  | succ n ih =>
    cases i with
    | zero =>
      rw [WeakBond.front]
      let A := changeField t 1 n 0
      simp only [sub_zero,add_zero]
      suffices goal : fromBlocks 0 1 (-1) 0 * fromBlocks A (t • 1) (t • 1) (-A) =
        -(fromBlocks A (t • 1) (t • 1) (-A) * fromBlocks 0 1 (-1) 0 :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) by exact goal
      rw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_neg]
      simp
    | succ i =>
      rw [WeakBond.behind]
      let A := link t 0 n i
      let E := rot n i
      suffices goal : fromBlocks E 0 0 (-E) * P t 1 A (T n) =
        -(P t 1 A (T n) * fromBlocks E 0 0 (-E) :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) by exact goal
      rw [P,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_neg]
      simp [A,E,mul_sub,sub_mul,ih,reverse_T]
      abel

end
end Theory.KitaevCut.BondBalance
