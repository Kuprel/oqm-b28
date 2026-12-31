import BoxesSquares
import CentralTest

/-!
# A necessary lower bound on one balanced count
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Boxes
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open PathGap

def Pass (n j : ℕ) : Prop :=
  reference n j ^ 2 ≤ 2^(67*(n+3)) * entry n (trials n) j j

theorem pass_of_high (hj : j ≤ steps n) (h : Central.High n j) : Pass n j := by
  have hm : 2^(n+2) * (j+1) ≤ 2^(3*(n+3)) := by
    have hb := Central.trial_bound n
    have hc := trials_ge hj
    calc
      _ ≤ 2^(n+3) * 4^(n+3) := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)
      _ = _ := by rw [show 4 = 2^2 by decide,← pow_mul,← pow_add]; congr 1; omega
  unfold Pass
  refine (Nat.pow_le_pow_left h 2).trans ?_
  rw [mul_pow]
  calc
    _ ≤ Central.amount n ^ 2 *
        (2^(n+2) * (j+1) * entry n (trials n) j j) :=
      Nat.mul_le_mul_left _ (square_le n _ j hj)
    _ ≤ Central.amount n ^ 2 * (2^(3*(n+3)) * entry n (trials n) j j) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
    _ = _ := by
      rw [← mul_assoc,Central.amount,← pow_mul,← pow_add,
        show 32*(n+3)*2+3*(n+3) = 67*(n+3) by omega]

theorem pass_of_zero (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hz : densityE α = 0) (n : ℕ) :
    Pass n (Central.index n α) :=
  pass_of_high (Central.index_lt n (Central.transform_mem ha)).le (Central.pass ha hz n)

end
end Theory.KitaevPauli.Ring.Boxes
