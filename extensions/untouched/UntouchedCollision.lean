import UntouchedFree

/-! An upper bound on the missing count by allowing the choice of one collision. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Untouched
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem avoid (k i j : ℕ) :
    k*k.choose j ≤ k*(k-i).choose j + i*j*k.choose j := by
  cases k with
  | zero => simp
  | succ k =>
    cases j with
    | zero => simp
    | succ j =>
      induction i with
      | zero => simp
      | succ i ih =>
        by_cases hi : i < k+1
        · have hc := Nat.mul_le_mul_left (k+1)
            (Nat.choose_le_choose j (show k+1-(i+1) ≤ k by omega))
          rw [Nat.add_one_mul_choose_eq] at hc
          rw [show k+1-i = k+1-(i+1)+1 by omega,Nat.choose_succ_succ' (k+1-(i+1)) j] at ih
          nlinarith only [ih,hc]
        · rw [show k+1-i = 0 by omega] at ih
          rw [show k+1-(i+1) = 0 by omega]
          nlinarith only [ih,Nat.zero_le ((j+1)*(k+1).choose (j+1))]

theorem collision (n k i j : ℕ) (hk : k < n+3) :
    k*bin2 n k i j ≤ k*entry n k i j + i*j*bin2 n k i j := by
  let t := 2^(n+2)*(n+3)^k*k.choose i
  have he : bin2 n k i j = t*k.choose j := rfl
  have hm : t*(k-i).choose j ≤ entry n k i j := multinomial _ _ _ _ hk
  rw [he]
  calc
    _ = t * (k*k.choose j) := by ring
    _ ≤ _ := Nat.mul_le_mul_left t (avoid k i j)
    _ = k*(t*(k-i).choose j) + i*j*(t*k.choose j) := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _

theorem remain (n k i j : ℕ) (hk : k < n+3) :
    (k-i*j)*bin2 n k i j ≤ k*entry n k i j := by
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
  exact collision n k i j hk

theorem covered (n k i j : ℕ) (hk : k < n+3) :
    k*(bin2 n k i j-entry n k i j) ≤ i*j*bin2 n k i j := by
  rw [Nat.mul_sub,Nat.sub_le_iff_le_add,add_comm]
  exact collision n k i j hk

end
end Theory.KitaevPauli.Ring.Untouched
